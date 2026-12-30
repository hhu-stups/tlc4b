MACHINE MultipleInit
/* several initial states, transitions between them and paths of different length */
VARIABLES x
INVARIANT x : 0..40
INITIALISATION x :: {0,3,20}
OPERATIONS
  inc = SELECT x < 40 THEN x := x+1 END;
  double = SELECT x < 20 THEN x := 2*x END;
  choose(y) = SELECT y : 1..3 & x > 30 THEN x := y END
END
