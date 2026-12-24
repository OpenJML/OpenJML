#!/usr/bin/env python3
"""Nightly issue counts for a GitHub repository: total, open and closed issues (not pull requests)
as of 23:59:59 local time each day, written as CSV and charted (total vs closed) as an SVG.

Usage: tools/issue_history.py [--repo OWNER/NAME] [--days N] [--tz ZONE] [--out PREFIX]
  defaults: --repo OpenJML/OpenJML --days 730 --tz <system local> --out issue-history
Writes PREFIX.csv and PREFIX.svg. Needs an authenticated 'gh' CLI.

An issue counts as closed at an instant if its last close/reopen event before then was a close,
so reopened issues are counted correctly.
"""
import argparse, csv, datetime as dt, json, subprocess, sys
from zoneinfo import ZoneInfo

QUERY = """
query($owner:String!, $name:String!, $cursor:String) {
  repository(owner:$owner, name:$name) {
    issues(first:100, after:$cursor, orderBy:{field:CREATED_AT, direction:ASC}) {
      pageInfo { hasNextPage endCursor }
      nodes {
        createdAt
        timelineItems(first:50, itemTypes:[CLOSED_EVENT, REOPENED_EVENT]) {
          nodes { __typename ... on ClosedEvent { createdAt } ... on ReopenedEvent { createdAt } }
        }
      }
    }
  }
}"""


def ts(s):
    return dt.datetime.fromisoformat(s.replace("Z", "+00:00"))


def fetch(owner, name):
    """Each issue as (created, [(time, is_close), ...] sorted)"""
    issues, cursor = [], None
    while True:
        args = ["gh", "api", "graphql", "-f", "query=" + QUERY, "-F", "owner=" + owner, "-F", "name=" + name]
        if cursor:
            args += ["-F", "cursor=" + cursor]
        page = json.loads(subprocess.run(args, check=True, capture_output=True, text=True).stdout)
        conn = page["data"]["repository"]["issues"]
        for n in conn["nodes"]:
            events = sorted((ts(e["createdAt"]), e["__typename"] == "ClosedEvent")
                            for e in n["timelineItems"]["nodes"])
            issues.append((ts(n["createdAt"]), events))
        if not conn["pageInfo"]["hasNextPage"]:
            return issues
        cursor = conn["pageInfo"]["endCursor"]


def counts_at(issues, t):
    total = closed = 0
    for created, events in issues:
        if created > t:
            continue
        total += 1
        state = False
        for when, is_close in events:
            if when > t:
                break
            state = is_close
        closed += state
    return total, total - closed, closed


def svg_chart(rows, title):
    """Line chart of total and closed issues by date"""
    W, H, L, R, T, B = 960, 480, 70, 140, 50, 60
    pw, ph = W - L - R, H - T - B
    ymax = max(r[1] for r in rows)
    step = 10 ** (len(str(ymax)) - 1)
    ymax = (ymax // step + 1) * step
    n = len(rows)
    x = lambda i: L + pw * i / max(n - 1, 1)
    y = lambda v: T + ph * (1 - v / ymax)
    out = [f'<svg xmlns="http://www.w3.org/2000/svg" width="{W}" height="{H}" font-family="sans-serif" font-size="12">',
           f'<rect width="{W}" height="{H}" fill="white"/>',
           f'<text x="{L}" y="28" font-size="16" font-weight="bold">{title}</text>']
    for k in range(0, 6):
        v = ymax * k / 5
        out.append(f'<line x1="{L}" x2="{L+pw}" y1="{y(v):.1f}" y2="{y(v):.1f}" stroke="#e5e5e5"/>')
        out.append(f'<text x="{L-8}" y="{y(v)+4:.1f}" text-anchor="end" fill="#555">{int(v)}</text>')
    last_month = None
    for i, r in enumerate(rows):
        d = r[0]
        if d.day == 1 and d.month in (1, 4, 7, 10) and d.month != last_month:
            last_month = d.month
            out.append(f'<line x1="{x(i):.1f}" x2="{x(i):.1f}" y1="{T+ph}" y2="{T+ph+5}" stroke="#555"/>')
            out.append(f'<text x="{x(i):.1f}" y="{T+ph+20}" text-anchor="middle" fill="#555">{d:%b %Y}</text>')
    out.append(f'<line x1="{L}" x2="{L+pw}" y1="{T+ph}" y2="{T+ph}" stroke="#555"/>')
    for col, color, label in ((1, "#2a6fdb", "Total"), (3, "#2e9e5b", "Closed")):
        pts = " ".join(f"{x(i):.1f},{y(r[col]):.1f}" for i, r in enumerate(rows))
        out.append(f'<polyline points="{pts}" fill="none" stroke="{color}" stroke-width="2"/>')
        out.append(f'<text x="{L+pw+8}" y="{y(rows[-1][col])+4:.1f}" fill="{color}">{label} {rows[-1][col]}</text>')
    out.append("</svg>")
    return "\n".join(out)


def main():
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    ap.add_argument("--repo", default="OpenJML/OpenJML")
    ap.add_argument("--days", type=int, default=730)
    ap.add_argument("--tz", default=None, help="IANA zone for 23:59:59; default the system's")
    ap.add_argument("--out", default="issue-history")
    a = ap.parse_args()
    tz = ZoneInfo(a.tz) if a.tz else dt.datetime.now().astimezone().tzinfo
    owner, name = a.repo.split("/")
    issues = fetch(owner, name)
    today = dt.datetime.now(tz).date()
    rows = []
    for k in range(a.days, -1, -1):
        d = today - dt.timedelta(days=k)
        t = dt.datetime.combine(d, dt.time(23, 59, 59), tz)
        rows.append((d, *counts_at(issues, t)))
    with open(a.out + ".csv", "w", newline="") as f:
        w = csv.writer(f)
        w.writerow(["date", "total", "open", "closed"])
        w.writerows((d.isoformat(), *r) for d, *r in rows)
    with open(a.out + ".svg", "w") as f:
        f.write(svg_chart(rows, f"{a.repo} issues at 23:59:59 each day: total vs closed"))
    print(f"{len(issues)} issues fetched; wrote {a.out}.csv and {a.out}.svg")


if __name__ == "__main__":
    sys.exit(main())
