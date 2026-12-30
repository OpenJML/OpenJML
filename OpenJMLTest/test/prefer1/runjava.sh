## This script is sourced

OJB="openjml -java -cp ."

rm -f src/A.class A.class

## Using src/A.java
showexit $OJB src/A.java Test.java

## Using ./A.java
showexit $OJB A.java Test.java

cp src/A.class .

## Using ./A.class, from src/A.java
showexit $OJB -Xprefer:newer Test.java

## Using ./A.java
showexit $OJB -Xprefer:source Test.java

rm -f src/A.class A.class
