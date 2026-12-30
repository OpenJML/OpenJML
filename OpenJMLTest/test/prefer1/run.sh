## This script is sourced

rm -f src/A.class A.class
## Using src/A.java
showexit openjml --compile src/A.java Test.java

## Using ./A.java
showexit openjml A.java Test.java

showexit openjml --rac src/A.java
cp src/A.class .

## Using ./A.class, from src/A.java
showexit openjml -cp . -Xprefer:newer Test.java

## Using ./A.java
showexit openjml -cp . -Xprefer:source Test.java

rm -f src/A.class A.class
