MACHINE Branching
/* 217 distinct states, many of them reachable by paths of different length */
VARIABLES x, y
INVARIANT x : 0..30 & y : 0..6
INITIALISATION x := 0 || y := 0
OPERATIONS
  inc = SELECT x < 30 THEN x := x+1 END;
  jump = SELECT x < 15 THEN x := 2*x+1 END;
  up = SELECT y < 6 & x mod 3 = 0 THEN y := y+1 END;
  back = SELECT x > 4 THEN x := x-4 END;
  reset = BEGIN x := 0 END
END
