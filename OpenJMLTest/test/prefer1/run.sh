## This script is sourced

rm -f src/A.class A.class
## Using src/A.java
expect_exit 1 openjml --compile src/A.java Test.java

## Using ./A.java
expect_exit 1 openjml A.java Test.java

expect_exit 0 openjml --rac src/A.java
cp src/A.class .

## Using ./A.class, from src/A.java
expect_exit 1 openjml -cp . -Xprefer:newer Test.java

## Using ./A.java
expect_exit 1 openjml -cp . -Xprefer:source Test.java

rm -f src/A.class A.class
