MACHINE Counter
/* 11 distinct states, deadlock for x = 10 */
VARIABLES x
INVARIANT x : 0..10
INITIALISATION x := 0
OPERATIONS
  inc = SELECT x < 10 THEN x := x+1 END
END
