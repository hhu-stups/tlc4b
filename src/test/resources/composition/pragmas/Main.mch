/*@generated*/
MACHINE Main
SEES Seen
VARIABLES x
INVARIANT /*@label type */ x : 0..k
INITIALISATION x := 0 /*@desc initial value */
OPERATIONS
	op = BEGIN x := k END /*@desc description of the operation */
END
