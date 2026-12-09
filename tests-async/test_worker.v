From elpi Require Import elpi.

(* The proof workers must find the units of a tactic. The dune file starts
   the workers with a flag; without the flag, [par:] runs in the main
   process and the test checks nothing. *)

Elpi Db worker.db lp:{{ pred triv i:goal, o:list sealed-goal. }}.
Elpi Accumulate worker.db lp:{{ triv G GL :- refine {{ I }} G GL. }}.

Elpi Tactic triv.
Elpi Accumulate Db worker.db.
Elpi Accumulate lp:{{ solve G GL :- triv G GL. }}.

Goal True /\ True.
Proof. split. par: elpi triv. Qed.
