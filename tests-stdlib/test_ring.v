From elpi Require Import elpi.
From Stdlib Require Import ZArith Lia.

(* we test we can call ML tactics *)

Elpi Tactic mp_lia.
Elpi Accumulate lp:{{
  % Stdlib up to 9.2 uses the plugin of rocq-runtime
  pred plugin -> string.
  plugin "rocq-runtime.plugins.micromega" :-
    coq.locate-all "micromega_plugin.witness.ZArithProof" [], !.
  plugin "rocq-micromega-plugin.plugin".

  solve G GL :- plugin P, coq.ltac.call-mltac P "Lia" 0 G GL ok.
}}.
Tactic Notation "mylia" :=
  Zify.zify; elpi mp_lia ltac_tactic:(zchecker).

Open Scope Z.

Goal 0 = 0 :> Z.
mylia.
Qed.

From Stdlib Require Import Ring.

Ltac xx rl :=
  let G := Get_goal in
  ring_lookup (PackRing Ring_simplify) [] rl G.

Elpi Tactic test.
Elpi Accumulate lp:{{
  solve (goal C R T E []) GL :- coq.ltac.call-ltac1 "xx" (goal C R T E [trm {{ 0 + 0 }}]) GL ok.
}}.

Goal forall f, 0 = f (0 + 0) :> Z.
intro f.
elpi test.
match goal with |- 0 = f 0 => idtac end.
Abort.
