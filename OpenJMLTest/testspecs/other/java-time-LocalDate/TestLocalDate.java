import java.time.*;

public class TestLocalDate {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        constants();
        wrong_constants_1();
        wrong_constants_2();
        construct();
        wrong_construct_1();
        wrong_construct_2();
        dayOfYear();
        wrong_dayOfYear();
        lengths();
        wrong_lengths_1();
        wrong_lengths_2();
        withers();
        wrong_withers_1();
        wrong_withers_2();
        wrong_withers_3();
        years();
        wrong_years_1();
        wrong_years_2();
        months();
        wrong_months_1();
        wrong_months_2();
        wrong_months_3();
        days();
        wrong_days_1();
        wrong_days_2();
        wrong_days_3();
        wrong_days_4();
        epochDays(); sameDate(LocalDate.of(2000, 1, 2), LocalDate.of(2000, 1, 2));
        wrong_epochDays_1();
        wrong_epochDays_2();
        wrong_epochDays_3();
        comparison();
        wrong_comparison_1();
        wrong_comparison_2();
        exceptions();
        System.out.println("DONE");
    }

    public static void constants() {
        //@ check LocalDate.EPOCH.getYear() == 1970 && LocalDate.EPOCH.getMonthValue() == 1 && LocalDate.EPOCH.toEpochDay() == 0;
        //@ check LocalDate.MAX.getDayOfMonth() == 31;
    }

    public static void construct() {
        LocalDate a = LocalDate.of(2024, 2, 29);
        //@ check a.getYear() == 2024 && a.getMonthValue() == 2 && a.getDayOfMonth() == 29;
        //@ check a.getMonth() == Month.FEBRUARY && a.isLeapYear();
    }

    public static void dayOfYear() {
        LocalDate b = LocalDate.of(2023, Month.DECEMBER, 31);
        //@ check b.getMonthValue() == 12 && b.getDayOfYear() == 365;
    }

    public static void lengths() {
        LocalDate a = LocalDate.of(2023, 2, 1);
        //@ check a.lengthOfMonth() == 28 && a.lengthOfYear() == 365 && !a.isLeapYear();
        LocalDate b = LocalDate.of(2000, 4, 10);
        //@ check b.lengthOfMonth() == 30 && b.lengthOfYear() == 366;
    }

    public static void withers() {
        LocalDate a = LocalDate.of(2024, 3, 31);
        LocalDate b = a.withMonth(4);
        //@ check b.getMonthValue() == 4 && b.getDayOfMonth() == 30;
        LocalDate c = LocalDate.of(2024, 2, 29).withYear(2023);
        //@ check c.getMonthValue() == 2 && c.getDayOfMonth() == 28;
        LocalDate d = a.withDayOfMonth(1);
        //@ check d.getYear() == 2024 && d.getMonthValue() == 3 && d.getDayOfMonth() == 1;
    }

    public static void years() {
        LocalDate a = LocalDate.of(2024, 2, 29);
        LocalDate b = a.plusYears(4);
        //@ check b.getYear() == 2028 && b.getDayOfMonth() == 29;
        LocalDate c = a.minusYears(1);
        //@ check c.getYear() == 2023 && c.getMonthValue() == 2 && c.getDayOfMonth() == 28;
    }

    public static void months() {
        LocalDate a = LocalDate.of(2024, 1, 31);
        LocalDate b = a.plusMonths(1);
        //@ check b.getYear() == 2024 && b.getMonthValue() == 2 && b.getDayOfMonth() == 29;
        LocalDate c = a.minusMonths(13);
        //@ check c.getYear() == 2022 && c.getMonthValue() == 12 && c.getDayOfMonth() == 31;
        LocalDate d = a.plusMonths(11);
        //@ check d.getYear() == 2024 && d.getMonthValue() == 12;
    }

    public static void days() {
        LocalDate a = LocalDate.of(2024, 5, 10);
        LocalDate b = a.plusDays(15);
        //@ check b.getYear() == 2024 && b.getMonthValue() == 5 && b.getDayOfMonth() == 25;
        LocalDate c = a.minusDays(9);
        //@ check c.getDayOfMonth() == 1 && c.getMonthValue() == 5;
        LocalDate d = a.plusDays(30);
        //@ check d.toEpochDay() == a.toEpochDay() + 30;
        LocalDate e = a.plusWeeks(2);
        //@ check e.toEpochDay() == a.toEpochDay() + 14;
    }

    public static void epochDays() {
        LocalDate a = LocalDate.ofEpochDay(0);
        //@ check a.toEpochDay() == 0;
        LocalDate b = LocalDate.ofEpochDay(4);
        //@ check b.getDayOfWeek() == DayOfWeek.MONDAY; // 1970-01-05
        //@ check LocalDate.EPOCH.getDayOfWeek() == DayOfWeek.THURSDAY;
    }

    public static void comparison() {
        LocalDate a = LocalDate.of(2024, 5, 10);
        LocalDate b = LocalDate.of(2024, 6, 1);
        boolean bb = a.compareTo(b) < 0 && a.isBefore(b) && !a.isAfter(b) && !a.isEqual(b);
        //@ check bb;
        bb = a.equals(LocalDate.of(2024, 5, 10)) && !a.equals(b) && !a.equals("2024-05-10");
        //@ check bb;
    }

    public static void exceptions() {
        try {
            LocalDate.of(2023, 2, 29);
            //@ unreachable;
        } catch (DateTimeException e) {
        }
        try {
            LocalDate.of(2024, 13, 1);
            //@ unreachable;
        } catch (DateTimeException e) {
        }
        try {
            LocalDate.MAX.plusDays(1);
            //@ unreachable;
        } catch (DateTimeException | ArithmeticException e) {
        }
        try {
            LocalDate.of(2024, 4, 30).withDayOfMonth(31);
            //@ unreachable;
        } catch (DateTimeException e) {
        }
    }

    public static void wrong_constants_1() {
        //@ check !(LocalDate.EPOCH.getYear() == 1970 && LocalDate.EPOCH.getMonthValue() == 1 && LocalDate.EPOCH.toEpochDay() == 0);
    }

    public static void wrong_constants_2() {
        //@ check LocalDate.MAX.getDayOfMonth() != 31;
    }

    public static void wrong_construct_1() {
        LocalDate a = LocalDate.of(2024, 2, 29);
        //@ check !(a.getYear() == 2024 && a.getMonthValue() == 2 && a.getDayOfMonth() == 29);
    }

    public static void wrong_construct_2() {
        LocalDate a = LocalDate.of(2024, 2, 29);
        //@ check !(a.getMonth() == Month.FEBRUARY && a.isLeapYear());
    }

    public static void wrong_dayOfYear() {
        LocalDate b = LocalDate.of(2023, Month.DECEMBER, 31);
        //@ check !(b.getMonthValue() == 12 && b.getDayOfYear() == 365);
    }

    public static void wrong_lengths_1() {
        LocalDate a = LocalDate.of(2023, 2, 1);
        //@ check !(a.lengthOfMonth() == 28 && a.lengthOfYear() == 365 && !a.isLeapYear());
    }

    public static void wrong_lengths_2() {
        LocalDate a = LocalDate.of(2023, 2, 1);
        LocalDate b = LocalDate.of(2000, 4, 10);
        //@ check !(b.lengthOfMonth() == 30 && b.lengthOfYear() == 366);
    }

    public static void wrong_withers_1() {
        LocalDate a = LocalDate.of(2024, 3, 31);
        LocalDate b = a.withMonth(4);
        //@ check !(b.getMonthValue() == 4 && b.getDayOfMonth() == 30);
    }

    public static void wrong_withers_2() {
        LocalDate a = LocalDate.of(2024, 3, 31);
        LocalDate b = a.withMonth(4);
        LocalDate c = LocalDate.of(2024, 2, 29).withYear(2023);
        //@ check !(c.getMonthValue() == 2 && c.getDayOfMonth() == 28);
    }

    public static void wrong_withers_3() {
        LocalDate a = LocalDate.of(2024, 3, 31);
        LocalDate b = a.withMonth(4);
        LocalDate c = LocalDate.of(2024, 2, 29).withYear(2023);
        LocalDate d = a.withDayOfMonth(1);
        //@ check !(d.getYear() == 2024 && d.getMonthValue() == 3 && d.getDayOfMonth() == 1);
    }

    public static void wrong_years_1() {
        LocalDate a = LocalDate.of(2024, 2, 29);
        LocalDate b = a.plusYears(4);
        //@ check !(b.getYear() == 2028 && b.getDayOfMonth() == 29);
    }

    public static void wrong_years_2() {
        LocalDate a = LocalDate.of(2024, 2, 29);
        LocalDate b = a.plusYears(4);
        LocalDate c = a.minusYears(1);
        //@ check !(c.getYear() == 2023 && c.getMonthValue() == 2 && c.getDayOfMonth() == 28);
    }

    public static void wrong_months_1() {
        LocalDate a = LocalDate.of(2024, 1, 31);
        LocalDate b = a.plusMonths(1);
        //@ check !(b.getYear() == 2024 && b.getMonthValue() == 2 && b.getDayOfMonth() == 29);
    }

    public static void wrong_months_2() {
        LocalDate a = LocalDate.of(2024, 1, 31);
        LocalDate b = a.plusMonths(1);
        LocalDate c = a.minusMonths(13);
        //@ check !(c.getYear() == 2022 && c.getMonthValue() == 12 && c.getDayOfMonth() == 31);
    }

    public static void wrong_months_3() {
        LocalDate a = LocalDate.of(2024, 1, 31);
        LocalDate b = a.plusMonths(1);
        LocalDate c = a.minusMonths(13);
        LocalDate d = a.plusMonths(11);
        //@ check !(d.getYear() == 2024 && d.getMonthValue() == 12);
    }

    public static void wrong_days_1() {
        LocalDate a = LocalDate.of(2024, 5, 10);
        LocalDate b = a.plusDays(15);
        //@ check !(b.getYear() == 2024 && b.getMonthValue() == 5 && b.getDayOfMonth() == 25);
    }

    public static void wrong_days_2() {
        LocalDate a = LocalDate.of(2024, 5, 10);
        LocalDate b = a.plusDays(15);
        LocalDate c = a.minusDays(9);
        //@ check !(c.getDayOfMonth() == 1 && c.getMonthValue() == 5);
    }

    public static void wrong_days_3() {
        LocalDate a = LocalDate.of(2024, 5, 10);
        LocalDate b = a.plusDays(15);
        LocalDate c = a.minusDays(9);
        LocalDate d = a.plusDays(30);
        //@ check !(d.toEpochDay() == a.toEpochDay() + 30);
    }

    public static void wrong_days_4() {
        LocalDate a = LocalDate.of(2024, 5, 10);
        LocalDate b = a.plusDays(15);
        LocalDate c = a.minusDays(9);
        LocalDate d = a.plusDays(30);
        LocalDate e = a.plusWeeks(2);
        //@ check !(e.toEpochDay() == a.toEpochDay() + 14);
    }

    public static void wrong_epochDays_1() {
        LocalDate a = LocalDate.ofEpochDay(0);
        //@ check a.toEpochDay() != 0;
    }

    public static void wrong_epochDays_2() {
        LocalDate a = LocalDate.ofEpochDay(0);
        LocalDate b = LocalDate.ofEpochDay(4);
        //@ check b.getDayOfWeek() != DayOfWeek.MONDAY;
    }

    public static void wrong_epochDays_3() {
        LocalDate a = LocalDate.ofEpochDay(0);
        LocalDate b = LocalDate.ofEpochDay(4);
        //@ check LocalDate.EPOCH.getDayOfWeek() != DayOfWeek.THURSDAY;
    }

    public static void wrong_comparison_1() {
        LocalDate a = LocalDate.of(2024, 5, 10);
        LocalDate b = LocalDate.of(2024, 6, 1);
        boolean bb = a.compareTo(b) < 0 && a.isBefore(b) && !a.isAfter(b) && !a.isEqual(b);
        //@ check !bb;
    }

    public static void wrong_comparison_2() {
        LocalDate a = LocalDate.of(2024, 5, 10);
        LocalDate b = LocalDate.of(2024, 6, 1);
        boolean bb = a.compareTo(b) < 0 && a.isBefore(b) && !a.isAfter(b) && !a.isEqual(b);
        bb = a.equals(LocalDate.of(2024, 5, 10)) && !a.equals(b) && !a.equals("2024-05-10");
        //@ check !bb;
    }

    // Dates with the same year, month and day have the same epoch day
    public static void sameDate(LocalDate a, LocalDate b) {
        //@ assume a.getYear() == b.getYear() && a.getMonthValue() == b.getMonthValue() && a.getDayOfMonth() == b.getDayOfMonth();
        //@ check a.toEpochDay() == b.toEpochDay();
        LocalDate c = LocalDate.of(2024, 3, 1);
        LocalDate d = LocalDate.of(2024, 3, 1);
        //@ check c.toEpochDay() == d.toEpochDay();
    }
}
