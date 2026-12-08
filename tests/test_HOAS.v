From elpi Require Import elpi.

(* A section variable can be cleared from a goal and replaced by a proof
   variable with the same name, e.g. by specialize *)
Elpi Tactic hole_under_binder.
Elpi Accumulate lp:{{
  solve G GL :- refine {{ fun x : nat => _ }} G GL.
}}.

Section s.
  Variable A : Type.
  Variable a : A.
  Hypothesis HP : forall n : nat, n = n.
  Variable b : A.

  Goal nat -> True.
  Proof.
    specialize (HP 0).
    elpi hole_under_binder.
    Check HP : 0 = 0.
    Fail pose proof (HP 1) as H1.
    exact I.
  Qed.

  Goal nat -> a = a.
  Proof.
    clear b.
    specialize (HP 0).
    elpi hole_under_binder.
    Check HP : 0 = 0.
    Fail Check b.
    reflexivity.
  Qed.

End s.

(* Same, but the section variable is specialized by Ltac code called by
   the elpi tactic *)
Ltac spec_HP H := specialize (H 0).
Elpi Tactic ltac_then_hole_under_binder.
Elpi Accumulate lp:{{
  solve (goal _ _ _ _ [trm H] as G) GL :-
    coq.ltac.call "spec_HP" [trm H] G [G1],
    coq.ltac.open (refine {{ fun x : nat => _ }}) G1 GL.
}}.

Section s2.
  Variable A : Type.
  Variable a : A.
  Hypothesis HP : forall n : nat, n = n.
  Variable b : A.

  Goal nat -> True.
  Proof.
    elpi ltac_then_hole_under_binder (HP).
    Check HP : 0 = 0.
    Fail pose proof (HP 1) as H1.
    exact I.
  Qed.

End s2.

(* Each goal hides its own section variables *)
Elpi Tactic all_hole_under_binder.
Elpi Accumulate lp:{{
  msolve GL NewGL :-
    coq.ltac.all (coq.ltac.open (refine {{ fun x : nat => _ }})) GL NewGL.
}}.

Section s2bis.
  Hypothesis HP : forall n : nat, n = n.
  Variable b : bool.

  Goal (nat -> True) /\ (nat -> True).
  Proof.
    split; [ specialize (HP 0) | ].
    all: elpi all_hole_under_binder.
    - Check HP : 0 = 0. exact I.
    - Check HP : forall n, n = n. exact I.
  Qed.

  (* in elpi query the whole goal context is implicit, as the section is *)
  Goal forall y : nat, y = y /\ b = b.
  Proof.
    intro y.
    specialize (HP 0).
    elpi query lp:{{ coq.say "query ok" }}.
    split; reflexivity.
  Qed.

End s2bis.

(* The body of a section variable is not visible in goals for opaque Let,
   or after clearbody, but they are still section variables *)
Elpi Tactic no_proof_vars.
Elpi Accumulate lp:{{
  solve (goal [] _ _ _ _) _ :- coq.say "no proof variables".
  solve (goal Ctx _ _ _ _) _ :- coq.error "unexpected proof variables" Ctx.
}}.

Section s3.
  Let L1 : True. Proof. exact I. Qed.
  Let L2 : nat := 3.
  Let L3 : nat := 4.
  Variable v : nat.

  Goal nat -> L2 = L2 /\ L3 = L3 /\ L1 = L1 /\ v = v.
  Proof.
    elpi no_proof_vars.
    clearbody L3.
    elpi no_proof_vars.
    elpi hole_under_binder.
    split; [|split; [|split]]; reflexivity.
  Qed.

End s3.

Elpi Tactic test1.
Elpi Accumulate lp:{{

solve G GS :- pi x\
  coq.sigma.print,
  print_constraints,
  refine {{ fun w : _ => _ }} G GS.
}}.


Lemma test (x : nat) : bool -> True.
Proof.

elpi test1.

Abort.

Ltac foobar x := idtac x; eapply x.

(* TODO: test evar type with a binder *)

Elpi Tactic test2.
Elpi Accumulate lp:{{

solve (goal [decl T _ _ | _ ] _ _ _ _ as G) GS :-
  coq.ltac.call "foobar" [trm T] G GS ok,
  coq.say GS.

}}.


Lemma test  : (forall b: ( forall b : bool, b = b), True) -> True.
Proof.
intro.
elpi test2.
intro; reflexivity.
Qed.



Module kwd.

Parameter x : bool.

Elpi Command kwd.
Elpi Accumulate lp:{{
  main L :- coq.say L.
}}.


Elpi kwd fun in as 4 end match return => : := { } ; , | "x" 1 H (fun x => match x as y in False return nat with end).

End kwd.

Elpi Command test.

Elpi Query lp:{{
  std.do! [coq.env.begin-section "xxxxx", coq.env.end-section]
}} lp:{{
  coq.env.begin-section "xxxxx",
  coq.univ.new U,
  T = sort (typ U),
  coq.env.add-section-variable "a" _ T _,
  coq.env.end-section
}}.

Elpi Db univs.db lp:{{ pred u -> univ. }}.
Elpi Command test_u.
Elpi Accumulate Db univs.db.
Elpi Query lp:{{
  coq.univ.new U,
  coq.elpi.accumulate current "univs.db" (clause _ _ (u U))
}}.

Universe foo.

Elpi Query lp:{{
  {{ Type@{foo} }} = sort (typ U),
  coq.elpi.accumulate current "univs.db" (clause _ _ (u U))
}}.


Axiom B : bool -> Type.
Axiom N : nat -> Type.

(* restriction *)
Elpi Query lp:{{
  pi w\
  @pi-decl `a` {{ bool }} a\
  pi e\
  @pi-decl `b` {{ B lp:a }} b\
  coq.typecheck {{ fun x (y z : N x) => lp:{{ X a {{x}} {{z}} }} }} _ ok.
}}.


(* option *)
Fail Elpi Query lp:{{
  @pi-decl `a` {{ bool }} a\
    coq.typecheck (X a a) _ ok
}}.
Elpi Query lp:{{
  @pi-decl `a` {{ bool }} a\
  coq.say "----------------------------------",
  (@holes! => coq.typecheck (X a a) TY ok),
  coq.sigma.print,
  coq.say (X a a) ":" TY.
}}.

(* primitive *)

Module Pint.

Elpi Command primitive.
Elpi Accumulate lp:{{
main [trm T] :-
  std.assert! (coq.reduction.native.norm T _ T1) "normal form is not an opinion",
  std.assert! (coq.reduction.vm.norm T _ T1) "normal form is not an opinion",
  std.assert! (coq.reduction.cbv.norm T T1) "normal form is not an opinion",
  std.assert! (coq.reduction.lazy.norm T T1) "normal form is not an opinion",
  std.assert! (coq.reduction.lazy.whd_all T T1) "normal form is not an opinion",
  coq.say "Raw term:" T "\nNice term:" {coq.term->string T} "\nRed:" {coq.term->string T1}.
}}.


From Corelib Require Import PrimInt63.
Elpi primitive (PrimInt63.add 2000000003333002 1).

From Corelib Require Import PrimFloat.
Open Scope float_scope.
Elpi primitive (2.4e13 + 1).
End Pint.

(* redflags *)

Elpi Query lp:{{
  T1 = {{ 1 + 2 }},
  T2 = {{ (fix plus n m {struct n} := match n with O => m | S p => S (plus p m) end) 1 2 }},
  coq.locate "plus" (const C),
  coq.redflags.add coq.redflags.nored [
    coq.redflags.const C,
  ] F,
  (@redflags! F => coq.reduction.cbv.norm T1 T),
  std.assert! (T = T2) "normal form is not an opinion".
}}.

Elpi Query lp:{{
  T1 = {{ 1 + 2 }},
  T2 = {{ (fun n m => match n with O => m | S p => S ((fix plus n m {struct n} := match n with O => m | S p => S (plus p m) end) p m) end) 1 2 }},
  coq.locate "plus" (const C),
  coq.redflags.add coq.redflags.nored [
    coq.redflags.const C,
    coq.redflags.fix,
  ] F,
  (@redflags! F => coq.reduction.cbv.norm T1 T),
  std.assert! (T = T2) "normal form is not an opinion".
}}.

Elpi Query lp:{{
  T1 = {{ 1 + 2 }},
  T2 = {{ match 1 with O => 2 | S p => S ((fix plus n m {struct n} := match n with O => m | S p => S (plus p m) end) p 2) end }},
  coq.locate "plus" (const C),
  coq.redflags.add coq.redflags.nored [
    coq.redflags.const C,
    coq.redflags.fix,
    coq.redflags.beta,
  ] F,
  (@redflags! F => coq.reduction.cbv.norm T1 T),
  std.assert! (T = T2) "normal form is not an opinion".
}}.

Elpi Query lp:{{
  T1 = {{ 1 + 2 }},
  T2 = {{ 3 }},
  coq.locate "plus" (const C),
  coq.redflags.add coq.redflags.nored [
    coq.redflags.const C,
    coq.redflags.fix,
    coq.redflags.beta,
    coq.redflags.match,
  ] F,
  (@redflags! F => coq.reduction.cbv.norm T1 T),
  std.assert! (T = T2) "normal form is not an opinion".
}}.

Module RP.
  Set Primitive Projections.
  Record r := mk_r { f : nat }.

Elpi Query lp:{{ std.spy-do! [
  app[primitive (proj P _)|_] = {{ (_).(f) }},
  coq.redflags.add coq.redflags.nored [
    coq.redflags.delta,
    coq.redflags.beta,
    coq.redflags.match,
  ] F,
  (@redflags! F => coq.reduction.cbv.norm {{ (mk_r 3).(f) }} R0),
  std.assert! (R0 = {{ (mk_r 3).(f) }}) "nored expected",
  coq.redflags.add coq.redflags.nored [
    coq.redflags.proj P,
    coq.redflags.delta,
    coq.redflags.beta,
    coq.redflags.match,
  ] FP,
  (@redflags! FP => coq.reduction.cbv.norm {{ (mk_r 3).(f) }} R1),
  std.assert! (R1 = {{ 3 }}) "red expected",
].
}}.
End RP.
  

(* ------------------------------------ *)

Module P.
Set Primitive Projections.

Unset Auto Template Polymorphism.
Record foo {A : Type} := { p1 : nat; p2 : A }.
Definition x : foo := {| p1 := 3; p2 := false |}.

Unset Primitive Projections.
End P.


Module P'.
  Record s (T : Type) := {
    proj1 : nat;
    proj2 : nat
  }.

  Elpi Query  lp:{{
    global (const C) = {{proj1}},
    coq.env.projection? C 1.
  }}.
End P'.


Module P''.
  #[local] Set Primitive Projections.
  Record s1 (T : Type) := {
    proj1 : nat;
    proj2 : nat
  }.

  Axiom (X : s1 nat).

  Elpi Query  lp:{{
    app[primitive (proj P _) | _] = {{X.(proj1 _)}},
    coq.env.primitive-projection? P C _,
    global (const C) = {{proj1}}.
  }}.

End P''.

Module P'''.
  #[local] Set Primitive Projections.
  #[local] Set Universe Polymorphism.
  Record s@{u} (T : Type@{u}) := { p : T }.
  Elpi Query lp:{{
    _ = {{ p }},
    _ = {{ p@{Set} }}
  }}.
End P'''.


Elpi Command primitive_proj.
Elpi Accumulate lp:{{
  main [str Kind, trm (global (indt I)), trm T, int N, trm V] :- std.do! [
    coq.env.projections I [_,_],
    coq.env.primitive-projections I [some (pr _ 1), some (pr _ 2)],
    coq.env.projections I [some P1, some P2],
    if (Kind = "primitive")
       (std.assert! (T = app[primitive (proj P N),A]) "not prim proj", coq.say P N A, coq.say {coq.term->string (primitive (proj P N))})
       (std.assert! (T = app[global(const X), _, A], (X = P1 ; X = P2)) "not regular proj"), coq.say X A,
    coq.say {coq.term->string T},
    std.assert! ( {{:gref P.p1 }} = const C) "wrong gref",
    std.assert! ( {{ @P.p1 }} = global (const C)) "wrong global",
    coq.env.const C BO _,
    coq.say BO,
    std.assert! (unwind {whd T []} V) "wrong value",
  ].
}}.


Elpi primitive_proj "primitive" (@P.foo) (P.x.(P.p1)) 1 (3%nat).
Elpi primitive_proj "primitive" (@P.foo) (P.x.(P.p2)) 2 (false).
(* FIXME, in raw mode this works
Elpi primitive_proj "regular"   (@P.foo) (@P.p1 _ P.x) 1 (3%nat).
Elpi primitive_proj "regular"   (@P.foo) (P.p2 P.x) 2 (false).
Elpi primitive_proj "regular"   (@P.foo) (P.x.(@P.p1 bool)) 1 (3%nat).
Elpi primitive_proj "regular"   (@P.foo) (P.x.(@P.p2 _)) 2 (false).
*)

(* glob of ifte *)

Elpi Command ifte.
Elpi Accumulate lp:{{

main [trm X] :-
  coq.elaborate-skeleton X _ _ ok.

}}.

Elpi ifte (if true then 1 else 2).

(* gref quotations *)

Register nat as elpi.test.nat.

Elpi Query lp:{{

  coq.locate "lib:elpi.test.nat" {{:gref nat }},
  coq.locate "nat" {{:gref lib:elpi.test.nat }}.

}}.

Polymorphic Definition toto (T1 T2 : Type) (x : T1) := x.
Polymorphic Definition titi := toto.

Elpi Query lp:{{
  coq.locate "titi" (const C),
  coq.env.const C Body Term,
  coq.say Body,
  coq.say Term.
}}.

Universes u1 u2.

Elpi Query lp:{{
  coq.say {{ toto }},         % pglobal (const «toto») X
  coq.say {{ toto@{u1 u2} }}, % pglobal (const «toto») «u1 u2»
  coq.say {coq.term->string {{ toto }}}.
}}.

Polymorphic Record F (T : Type) := Build_F { t : T }.
Polymorphic Definition fnat : F nat := {| t := 0%nat |}.

Elpi Query lp:{{
  T = {{ @t nat fnat }},
  coq.say T,
  coq.typecheck T Ty ok,
  coq.say T.
}}.

Section UPolyVar.

Polymorphic Variable n : nat.

Elpi Query lp:{{
  coq.locate "F" GRF,
  coq.typecheck (pglobal GRF I) TyF ok,
  GRF = indt Ind,

  % coq.env.indt
  (@uinstance! I => coq.env.indt Ind _ _ _ Arity K KTys).
  (@uinstance! I => coq.env.indt Ind _ _ _ Arity K _).
  (@uinstance! I => coq.env.indt Ind _ _ _ _ K KTys).
  (@uinstance! I => coq.env.indt Ind _ _ _ _ K _).
  (@uinstance! I => coq.env.indt Ind _ _ _ _ _ _).

  (@uinstance! _ => coq.env.indt Ind _ _ _ Arity1 K KTys1).
  (@uinstance! _ => coq.env.indt Ind _ _ _ Arity2 K _).
  (@uinstance! _ => coq.env.indt Ind _ _ _ _ K KTys3).
  (@uinstance! _ => coq.env.indt Ind _ _ _ _ K _).
  (@uinstance! _ => coq.env.indt Ind _ _ _ _ _ _).

  (@uinstance! A4 => coq.env.indt Ind _ _ _ Arity4 K KTys4).
  (@uinstance! A5 => coq.env.indt Ind _ _ _ Arity5 K _).
  (@uinstance! A6 => coq.env.indt Ind _ _ _ _ K KTys6).
  (@uinstance! A7 => coq.env.indt Ind _ _ _ _ K _).
  (@uinstance! A8 => coq.env.indt Ind _ _ _ _ _ _).

  (@uinstance! A4 => coq.env.indt Ind _ _ _ Arity4 K KTys4).
  (@uinstance! A5 => coq.env.indt Ind _ _ _ Arity5 K _).
  (@uinstance! A6 => coq.env.indt Ind _ _ _ _ K KTys6).

  coq.locate "Build_F" GRB,
  coq.typecheck (pglobal GRB I2) TyB ok,
  GRB = indc B,

  % coq.env.indc
  (@uinstance! I2 => coq.env.indc B _ _ _ TyB).
  (@uinstance! I2 => coq.env.indc B _ _ _ _).

  (@uinstance! _ => coq.env.indc B _ _ _ BTy2).
  (@uinstance! _ => coq.env.indc B _ _ _ _).

  (@uinstance! B1 => coq.env.indc B _ _ _ BTy3).
  (@uinstance! B2 => coq.env.indc B _ _ _ _).

  (@uinstance! B1 => coq.env.indc B _ _ _ BTy3).

  coq.locate "t" GRt,
  coq.typecheck (pglobal GRt I3) Tyt ok,
  GRt = const T,

  % coq.env.const
  % constant
  (@uinstance! I3 => coq.env.const T BoT TyT).
  (@uinstance! I3 => coq.env.const T BoT _).
  (@uinstance! I3 => coq.env.const T _ TyT).
  (@uinstance! I3 => coq.env.const T _ _).

  (@uinstance! _ => coq.env.const T BoT1 TyT1).
  (@uinstance! _ => coq.env.const T BoT2 _).
  (@uinstance! _ => coq.env.const T _ TyT3).
  (@uinstance! _ => coq.env.const T _ _).

  (@uinstance! D1 => coq.env.const T BoT4 TyT4).
  (@uinstance! D2 => coq.env.const T BoT5 _).
  (@uinstance! D3 => coq.env.const T _ TyT5).
  (@uinstance! D4 => coq.env.const T _ _).

  (@uinstance! D1 => coq.env.const T BoT4 TyT4).
  (@uinstance! D2 => coq.env.const T BoT5 _).
  (@uinstance! D3 => coq.env.const T _ TyT5).

  coq.locate "n" GRn,
  GRn = const N,

  % variable (non polymorphic)
  (@uinstance! _ => coq.env.const N BoN TyN).
  (@uinstance! _ => coq.env.const N BoN _).
  (@uinstance! _ => coq.env.const N _ TyN).
  (@uinstance! _ => coq.env.const N _ _).

  (@uinstance! I4 => coq.env.const N BoN TyN).
  (@uinstance! I4 => coq.env.const N BoN _).
  (@uinstance! I4 => coq.env.const N _ TyN).
  (@uinstance! I4 => coq.env.const N _ _).

  % coq.env.typeof
  % indt
  (@uinstance! I => coq.env.typeof GRF TyF).
  (@uinstance! I => coq.env.typeof GRF _).

  (@uinstance! _ => coq.env.typeof GRF TyF2).
  (@uinstance! _ => coq.env.typeof GRF _).

  (@uinstance! C1 => coq.env.typeof GRF TyF3).
  (@uinstance! C2 => coq.env.typeof GRF _).

  (@uinstance! C1 => coq.env.typeof GRF TyF3).

  % indc
  (@uinstance! I2 => coq.env.typeof GRB TyB).
  (@uinstance! I2 => coq.env.typeof GRB _).

  (@uinstance! _ => coq.env.typeof GRB TyB2).
  (@uinstance! _ => coq.env.typeof GRB _).

  (@uinstance! C3 => coq.env.typeof GRB TyB3).
  (@uinstance! C4 => coq.env.typeof GRB _).

  (@uinstance! C3 => coq.env.typeof GRB TyB3).

  % const
  (@uinstance! I3 => coq.env.typeof GRt TyT).
  (@uinstance! I3 => coq.env.typeof GRt _).

  (@uinstance! _ => coq.env.typeof GRt TyT6).
  (@uinstance! _ => coq.env.typeof GRt _).

  (@uinstance! C5 => coq.env.typeof GRt TyT7).
  (@uinstance! C6 => coq.env.typeof GRt _).

  (@uinstance! C5 => coq.env.typeof GRt TyT7).

  % var
  (@uinstance! I4 => coq.env.typeof GRn TyN).
  (@uinstance! I4 => coq.env.typeof GRn _).

  (@uinstance! _ => coq.env.typeof GRn TyN).
  (@uinstance! _ => coq.env.typeof GRn _).

  % coq.env.const-body
  % const
  (@uinstance! I3 => coq.env.const-body T BoT).
  (@uinstance! I3 => coq.env.const-body T _).

  (@uinstance! _ => coq.env.const-body T BoT6).
  (@uinstance! _ => coq.env.const-body T _).

  (@uinstance! E5 => coq.env.const-body T BoT7).
  (@uinstance! E6 => coq.env.const-body T _).

  (@uinstance! E5 => coq.env.const-body T BoT7).

  % var
  (@uinstance! I4 => coq.env.const-body N BoN).
  (@uinstance! I4 => coq.env.const-body N _).
  
  (@uinstance! _ => coq.env.const-body N BoN).
  @uinstance! _ => coq.env.const-body N _.
}}.

Elpi Query lp:{{
  coq.locate "F" GRF,
  GRF = indt Ind,

  % coq.env.indt
  (@uinstance! I => coq.env.indt-decl Ind Decl).
  coq.say I Decl,
  (@uinstance! I => coq.env.indt-decl Ind Decl1).
  coq.say I Decl1,

  (@uinstance! _ => coq.env.indt-decl Ind Decl2).
  coq.say Decl2.

}}.

End UPolyVar.

Elpi Query lp:{{
  coq.locate "F" GRF,
  coq.typecheck (pglobal GRF I1) _ ok,
  coq.typecheck (pglobal GRF I2) _ ok,
  coq.say I1 I2,
  coq.univ.print,
  coq.univ-instance.unify-eq GRF I1 I2 ok,
  coq.univ.print.
}}.

Elpi Query lp:{{
  coq.locate "F" GRF,
  coq.locate "fnat" GRfnat,
  coq.typecheck (pglobal GRF I1) _ ok,
  coq.typecheck (pglobal GRfnat I2) _ ok,
  coq.say I1 I2,
  coq.univ.print,
  coq.univ-instance.unify-eq GRF I1 I2 (error E),
  coq.say E,
  coq.univ.print.
}}.

Elpi Query lp:{{
  coq.locate "F" GRF,
  coq.typecheck (pglobal GRF I1) _ ok,
  coq.univ-instance I1 UL1,
  coq.univ-instance I1 [U],
  coq.univ-instance I2 [U].
}}.

Elpi Query lp:{{
  coq.locate "F" GRF,
  coq.typecheck (pglobal GRF I1) _ ok,
  coq.typecheck (pglobal GRF I2) _ ok,
  coq.univ-instance I1 [L1],
  coq.univ-instance I2 [L2],
  coq.univ.variable U1 L1,
  coq.univ.variable U2 L2,
  coq.sort.sup (typ U1) (typ U2),
  coq.univ-instance.unify-eq GRF I1 I2 (error E),
  coq.say E.
}}.

Cumulative Polymorphic Record F2@{+x} (T : Type@{x}) := Build_F2 { t2 : T }.

Elpi Query lp:{{
  coq.locate "F2" GRF,
  coq.typecheck (pglobal GRF I1) _ ok,
  coq.typecheck (pglobal GRF I2) _ ok,
  coq.univ-instance I1 [L1],
  coq.univ-instance I2 [L2],
  coq.univ.variable U1 L1,
  coq.univ.variable U2 L2,
  coq.sort.sup (typ U1) (typ U2),
  coq.univ.print,
  coq.univ-instance.unify-leq GRF I1 I2 ok. % why does this add a = not a <= ?
}}.

Elpi Query lp:{{
  coq.locate "F" GRF,
  coq.env.global GRF (pglobal GRF I1),
  coq.typecheck (pglobal GRF I2) _ ok,
  coq.univ-instance I1 [L1],
  coq.univ-instance I2 [L2],
  coq.univ.variable U1 L1,
  coq.univ.variable U2 L2,
  coq.sort.sup (typ U1) (typ U2),
  coq.univ.print,
  coq.univ-instance.unify-leq GRF I2 I1 (error E),
  coq.say E.
}}.

Elpi Query lp:{{
  coq.locate "nat" GR,
  coq.env.global GR (global GR)
}}.

Elpi Query lp:{{
  coq.locate "F" GR,
  coq.env.global GR (pglobal GR I)
}}.


Elpi Query lp:{{
  coq.locate "F" GR,
  not(coq.env.global GR (global GR))
}}.

Elpi Query lp:{{
  coq.locate "F" GR,
  (@uinstance! I => coq.say {coq.env.global GR}).
  coq.locate "Build_F" GR1,
  coq.say I,
  @uinstance! I => coq.say {coq.env.global GR1}.

}}.

Elpi Query lp:{{
  coq.univ-instance I [U,U],
  coq.say I
}}.


(*

#[universes(polymorphic)]
Definition poly@{x y | x < y } : Type@{y} := Type@{x}.
Set Printing Universes.
About poly.

#[universes(polymorphic)]
Inductive Box@{x y z} : Type@{z} := K : (Type@{x} -> Type@{y}) -> (Type@{y} -> Type@{x}) -> Box.
Set Printing Universes.
About Box.
*)

Elpi Query lp:{{
  
  Body = (sort (typ UX)),
  Type = (sort (typ UY)),
  coq.univ.print,
  coq.say "------------------",
  coq.typecheck Body Type ok,
  coq.univ.print,

  coq.univ.variable UX LX,
  coq.univ.variable UY LY,
  coq.univ.print,

  @udecl! [LX,LY] ff [lt LX LY] ff =>
    coq.env.add-const "poly" Body Type _ _.

/*
  @udecl-cumul! [invariant UX,auto UY,covar UZ| _] _ =>
    coq.env.add-indt (inductive "Box" tt (arity (sort (typ UZ))) i\[
      constructor "K" (arity
        prod `_` (prod `_` (sort (typ UX)) (_\sort (typ UY))) _\
        prod `_` (prod `_` (sort (typ UY)) (_\sort (typ UX))) _\
        i)
    ]) _.
*/
}}.

Set Printing Universes.
About poly.
Check poly@{Set Type}.
About Box.

Elpi Query lp:{{ 
  coq.say {{ Set }},
  coq.unify-eq {{ Set }} (sort (typ U)) ok
}}.

Polymorphic Inductive tree (A : Type) :=
| leaf : A -> tree A
| node : A -> list (tree A) -> tree A.
Set Printing Universes.
Print tree.
Elpi Query lp:{{
  std.do! [coq.env.begin-module "M" none, coq.env.end-module _]  
}} lp:{{
pglobal (indt I) _ = {{ tree }},
coq.env.indt-decl I D,
coq.env.begin-module "M" none,
coq.say D,
std.assert-ok! (coq.typecheck-indt-decl D) "D illtyped",
coq.univ.print,
coq.env.add-indt D _,
coq.env.end-module _
}}.

Elpi Command Comm.
Elpi Accumulate  lp:{{
  main [indt-decl X] :- coq.say X,
    coq.env.add-indt X _.
}}.
Elpi Comm Class c {A : Type} (x : A -> A).
Goal c S. Abort.

Elpi Query lp:{{
  coq.typecheck-ty (sort (typ X)) A ok,
  A = typ TX,
  not(coq.univ.alg-super X TX),
  coq.say X ":" TX,
  (@keep-alg-univs! => coq.typecheck-ty (sort (typ Y)) B ok),
  B = typ TY,
  coq.say Y ":" TY,
  coq.univ.alg-super Y TY,
  coq.say Y ":" TY
  .

}}.

(* mfix: mutual fixpoints *)

Fixpoint myeven (n : nat) : bool :=
  match n with O => true | S n' => myodd n' end
with myodd (n : nat) : bool :=
  match n with O => false | S n' => myeven n' end.

Fixpoint f3_0 (n : nat) : nat :=
  match n with O => 0 | S n' => f3_1 n' end
with f3_1 (n : nat) : nat :=
  match n with O => 1 | S n' => f3_2 n' end
with f3_2 (n : nat) : nat :=
  match n with O => 2 | S n' => f3_0 n' end.

Elpi Command test_mfix.
Elpi Accumulate lp:{{
main [trm T] :-
  coq.term->gref T (const C),
  coq.env.const C (some Body) _Ty,
  std.assert! (Body = mfix _ _ _) "expected mfix",
  coq.elaborate-skeleton Body ETy _ ok,
  coq.say {coq.gref->string (const C)} ":" {coq.term->string ETy}.
}}.

Elpi test_mfix (myeven).
Elpi test_mfix (myodd).
Elpi test_mfix (f3_0).
Elpi test_mfix (f3_1).
Elpi test_mfix (f3_2).

Elpi Command test_mfix_copy.
Elpi Accumulate lp:{{
main [trm T] :-
  coq.term->gref T (const C),
  coq.env.const C (some Body) _Ty,
  copy Body Body1,
  std.assert! (Body = Body1) "copy of mfix changed the term",
  coq.say "copy ok for" {coq.gref->string (const C)}.
}}.

Elpi test_mfix_copy (myeven).
Elpi test_mfix_copy (myodd).
Elpi test_mfix_copy (f3_0).
Elpi test_mfix_copy (f3_1).
Elpi test_mfix_copy (f3_2).

Elpi Command test_mfix_fold_map.
Elpi Accumulate lp:{{
:before "fold-map:start"
fold-map {{ true }} A {{ false }} A :- !.

main [trm T] :-
  coq.term->gref T (const C),
  coq.env.const C (some Body) _Ty,
  fold-map Body [] Body1 _,
  std.assert! (not(Body = Body1)) "fold-map did not traverse mfix bodies",
  coq.typecheck Body1 _ ok,
  coq.say "fold-map ok for" {coq.gref->string (const C)}.
}}.

Elpi test_mfix_fold_map (myeven).

(* constr2lp must read all mutual-fixpoint component types in the
   original outer context, before pushing any self-reference. *)
Elpi Command test_mfix_constr2lp_outer_ref.
Elpi Accumulate lp:{{
main [trm T] :-
  copy T T1,
  std.assert-ok! (coq.typecheck T1 _) "copy of mfix under binders is illtyped".
}}.

Elpi test_mfix_constr2lp_outer_ref
  (fun (B : Type) (d : B) =>
     fix f (n : nat) {struct n} : B := d
     with g (n : nat) {struct n} : B := d
     for f).

(* mfix component types must be read in the outer context,
   before self-refs are pushed. *)
Elpi Command test_mfix_outer_ref.
Elpi Accumulate lp:{{
main _ :-
  T = fun `B` (sort (typ _)) (bv\
        fun `default` bv (dv\
          mfix 0 0
            (mfix-ty `f` 0 (prod `n` {{ nat }} (_\ bv)) (fv\
              mfix-ty `g` 0 (prod `n` {{ nat }} (_\ bv)) (gv\
                mfix-bo [
                  fun `n` {{ nat }} (_\ dv),
                  fun `n` {{ nat }} (_\ dv)
                ]))))),
  coq.typecheck T _ ok.
}}.

Elpi test_mfix_outer_ref.

(* lp2constr must reject a mfix whose top-level recarg disagrees with
   the focused component's recarg.  Elpi reduction reads the top-level
   recarg, while Coq fixpoints store recargs per component. *)
Elpi Command test_mfix_bad_top_rno.
Elpi Accumulate lp:{{
main _ :-
  T = mfix 0 1
        (mfix-ty `f` 0 (prod `n` {{ nat }} (_\ {{ nat }})) (fv\
          mfix-ty `g` 0 (prod `n` {{ nat }} (_\ {{ nat }})) (gv\
            mfix-bo [
              fun `n` {{ nat }} (_\ {{ O }}),
              fun `n` {{ nat }} (_\ {{ O }})
            ]))),
  coq.typecheck T _ ok.
}}.

Fail Elpi test_mfix_bad_top_rno.

Elpi Query lp:{{

  @pi-decl `x` {{nat}} x\ sigma Term Stack Reduct\
    whd {{ myeven }} [{{ S lp:x }}] Term Stack,
    unwind Term Stack Reduct,
    std.assert! (Reduct =
      {{ fix xx (n : nat) {struct n} : bool :=
            match n with O => true | S n' => yy n' end
          with yy (n : nat) {struct n} : bool :=
            match n with O => false | S n' => xx n' end
          for yy lp:x }}
    ) "bad reduction",
    coq.unify-eq Reduct {{ myodd lp:x }} ok

}}.

Elpi Query lp:{{

  @pi-decl `x` {{nat}} x\ sigma Term Stack Reduct\
    whd {{ myeven }} [{{ lp:x }}] Term Stack,
    unwind Term Stack Reduct,
    std.assert! (Reduct =
      {{ fix xx (n : nat)  {struct n}: bool :=
            match n with O => true | S n' => yy n' end
          with yy (n : nat)  {struct n}: bool :=
            match n with O => false | S n' => xx n' end
          for xx lp:x }}
    ) "bad reduction",
    coq.unify-eq Reduct {{ myeven lp:x }} ok

}}.

Elpi Query lp:{{

  @pi-decl `x` {{nat}} x\ sigma Term Stack Reduct\
    whd {{ f3_0 }} [{{ lp:x }}] Term Stack,
    unwind Term Stack Reduct,
    std.assert! (Reduct =
      {{ fix xx (n : nat)  {struct n}: nat :=
            match n with O => 0 | S n' => yy n' end
          with yy (n : nat)  {struct n}: nat :=
            match n with O => 1 | S n' => zz n' end
          with zz (n : nat) {struct n} : nat :=
            match n with O => 2 | S n' => xx n' end
          for xx lp:x }}
    ) "bad reduction",
    coq.unify-eq Reduct {{ f3_0 lp:x }} ok

}}.

Elpi Query lp:{{

  @pi-decl `x` {{nat}} x\ sigma Term Stack Reduct\
    whd {{ f3_1 }} [{{ S lp:x }}] Term Stack,
    unwind Term Stack Reduct,
    std.assert! (Reduct =
      {{ fix xx (n : nat)  {struct n}: nat :=
            match n with O => 0 | S n' => yy n' end
          with yy (n : nat)  {struct n}: nat :=
            match n with O => 1 | S n' => zz n' end
          with zz (n : nat)  {struct n}: nat :=
            match n with O => 2 | S n' => xx n' end
          for zz lp:x }}
    ) "bad reduction",
    coq.unify-eq Reduct {{ f3_2 lp:x }} ok

}}.

Elpi Query lp:{{

  @pi-decl `x` {{nat}} x\ sigma Term Stack Reduct\
    whd {{ f3_2 }} [{{ S lp:x }}] Term Stack,
    unwind Term Stack Reduct,
    std.assert! (Reduct =
      {{ fix xx (n : nat)  {struct n}: nat :=
            match n with O => 0 | S n' => yy n' end
          with yy (n : nat)  {struct n}: nat :=
            match n with O => 1 | S n' => zz n' end
          with zz (n : nat) {struct n} : nat :=
            match n with O => 2 | S n' => xx n' end
          for xx lp:x }}
    ) "bad reduction",
    coq.unify-eq Reduct {{ f3_0 lp:x }} ok

}}.

Elpi Query lp:{{

  sigma Term Stack Reduct\
    whd {{ f3_0 3 }} [] Term Stack,
    unwind Term Stack Reduct,
    coq.unify-eq Reduct {{ 0 }} ok

}}.

Elpi Query lp:{{

  sigma Term Stack Reduct\
    whd {{ f3_1 3 }} [] Term Stack,
    unwind Term Stack Reduct,
    coq.unify-eq Reduct {{ 1 }} ok

}}.

Elpi Query lp:{{

  sigma Term Stack Reduct\
    whd {{ f3_2 3 }} [] Term Stack,
    unwind Term Stack Reduct,
    coq.unify-eq Reduct {{ 2 }} ok

}}.

Elpi Query lp:{{

  T = {{

    fun x : nat =>
      fix x (n : nat)  {struct n}: nat :=
            match n with O => 0 | S n' => y n' end
          with y (n : nat)  {struct n}: nat :=
            match n with O => 1 | S n' => x n' end
          for x

  }},
  coq.say {coq.term->string T},
  std.assert-ok! (coq.typecheck T _) "illtyped"


}}.

(************** *)

Inductive i1 (A: Type) (B : Type) : (forall x : nat, x + 1 = x) -> Prop :=
  | K11 : forall p, forall x : bool, x = x -> i2 A B -> i1 A B p -> i1 A B p
with i2 (A:Type) (B : Type) : Type := K21.

Elpi Query lp:{{
  {{ i1 }} = global (indt I),
  coq.env.indt-block I tt NP NUP [I,I2] SL KNL KTL,
  std.assert! (NP = 2) "NP",
  std.assert! (NUP = 2) "NUP",
  std.assert! (SL = [_,_]) "SL",
  std.assert! (KNL = [[_],[_]]) "KNL",
  std.assert! (KTL = [[_],[_]]) "KTL",
  coq.env.indt-decl I D,
  coq.env.indt-decl I2 D2,
  std.assert! (D = D2) "different inductives",
  coq.typecheck-indt-decl D ok.
}}.

(* -------- Relevance of binders -------- *)

Inductive sTrue : SProp := sI.

(* coq.string->name-relevant and coq.string->name-irrelevant *)
Elpi Query lp:{{
  coq.string->name "x" N,
  coq.name.relevant? N R,
  std.assert! (R = none) "coq.string->name should leave the mark unset",
  coq.string->name-relevant "x" NR,
  coq.name.relevant? NR RR,
  std.assert! (RR = some tt) "coq.string->name-relevant is not relevant",
  coq.string->name-irrelevant "x" NI,
  coq.name.relevant? NI RI,
  std.assert! (RI = some ff) "coq.string->name-irrelevant is not irrelevant".
}}.

(* coq.typecheck-relevance fixes both directions, on nested binders *)
Elpi Query lp:{{
  coq.locate "sTrue" (indt ST),
  coq.string->name-irrelevant "n" Nwrong,
  coq.string->name-relevant "p" Pwrong,
  coq.typecheck-relevance
    (prod Nwrong {{ nat }} _\ prod Pwrong (global (indt ST)) _\ {{ nat }}) T,
  T = prod Nfixed _ F, pi n\
  F n = prod Pfixed _ _,
  coq.name.relevant? Nfixed Rn,
  coq.name.relevant? Pfixed Rp,
  std.assert! (Rn = some tt) "the nat binder should have become relevant",
  std.assert! (Rp = some ff) "the SProp binder should have become irrelevant".
}}.

(* The binders of a match branch have to be pushed before its body is retyped:
   here [T], the type of [y], is the second de Bruijn index inside the branch
   and the first one outside it, where it is an SProp.  The kernel checks the
   marks, so the term is rejected on the mark alone if the branch's own binders
   are not in the environment. *)
Inductive box : Type := Box (T : Type) (t : T).

Definition sprop_before_match (P : SProp) (b : box) : nat :=
  match b with Box T t => (fun y : T => 0) t end.

Elpi Query lp:{{
  coq.locate "sprop_before_match" (const C),
  coq.env.const C (some Body) _,
  coq.typecheck-relevance Body Body1,
  coq.env.add-const "sprop_after_match" Body1 _ @transparent! _.
}}.

(* Same, for the binders of a fix: [Q], the type of [y], is shifted by the
   recursive binder [f]. *)
Definition sprop_before_fix (P : SProp) (Q : Type) (q : Q) : nat -> nat :=
  fix f (n : nat) : nat := (fun y : Q => 0) q.

Elpi Query lp:{{
  coq.locate "sprop_before_fix" (const C),
  coq.env.const C (some Body) _,
  coq.typecheck-relevance Body Body1,
  coq.env.add-const "sprop_after_fix" Body1 _ @transparent! _.
}}.

(* -------- CoFix / MCoFix -------- *)

CoInductive stream := SCons (h : nat) (t : stream).

CoFixpoint ones' : stream := SCons 1 ones'.

CoFixpoint zeros : stream := SCons 0 ones
with ones : stream := SCons 1 zeros.

Elpi Command test_cofix.
Elpi Accumulate lp:{{
main [trm T] :-
  coq.term->gref T (const C),
  coq.env.const C (some Body) _Ty,
  std.assert! (Body = cofix _ _ _) "expected cofix",
  coq.elaborate-skeleton Body ETy _ ok,
  coq.say {coq.gref->string (const C)} ":" {coq.term->string ETy}.
}}.

Elpi test_cofix (ones').

Elpi Command test_mcofix.
Elpi Accumulate lp:{{
main [trm T] :-
  coq.term->gref T (const C),
  coq.env.const C (some Body) _Ty,
  std.assert! (Body = mcofix _ _) "expected mcofix",
  coq.elaborate-skeleton Body ETy _ ok,
  coq.say {coq.gref->string (const C)} ":" {coq.term->string ETy}.
}}.

Elpi test_mcofix (zeros).
Elpi test_mcofix (ones).

Elpi Command test_cofix_copy.
Elpi Accumulate lp:{{
main [trm T] :-
  coq.term->gref T (const C),
  coq.env.const C (some Body) _Ty,
  copy Body Body1,
  std.assert! (Body = Body1) "copy of cofix changed the term",
  coq.say "copy ok for" {coq.gref->string (const C)}.
}}.

Elpi test_cofix_copy (ones').
Elpi test_cofix_copy (zeros).
Elpi test_cofix_copy (ones).

(* constr2lp must read all mutual-cofixpoint component types in the
   original outer context, before pushing any self-reference. *)
Elpi Command test_cofix_constr2lp_outer_ref.
Elpi Accumulate lp:{{
main [trm T] :-
  copy T T1,
  std.assert-ok! (coq.typecheck T1 _) "copy of cofix under binders is illtyped".
}}.

Elpi test_cofix_constr2lp_outer_ref
  (fun (d : nat) => cofix f : stream := SCons d f).

Elpi Command test_mcofix_constr2lp_outer_ref.
Elpi Accumulate lp:{{
main [trm T] :-
  copy T T1,
  std.assert-ok! (coq.typecheck T1 _) "copy of mcofix under binders is illtyped".
}}.

Elpi test_mcofix_constr2lp_outer_ref
  (fun (d1 d2 : nat) =>
     cofix f : stream := SCons d1 g
     with g : stream := SCons d2 f
     for f).

(* cofix component types must be read in the outer context, before
   self-refs are pushed. Unlike mfix, there is no rno to double-check. *)
Elpi Command test_cofix_outer_ref.
Elpi Accumulate lp:{{
main _ :-
  T = fun `d` {{ nat }} (dv\
        cofix `f` {{ stream }} (fv\ {{ SCons lp:dv lp:fv }})),
  coq.typecheck T _ ok.
}}.

Elpi test_cofix_outer_ref.

Elpi Command test_mcofix_outer_ref.
Elpi Accumulate lp:{{
main _ :-
  T = fun `d1` {{ nat }} (d1v\
        fun `d2` {{ nat }} (d2v\
          mcofix 0
            (mcofix-ty `f` {{ stream }} (fv\
              mcofix-ty `g` {{ stream }} (gv\
                mcofix-bo [
                  {{ SCons lp:d1v lp:gv }},
                  {{ SCons lp:d2v lp:fv }}
                ]))))),
  coq.typecheck T _ ok.
}}.

Elpi test_mcofix_outer_ref.

(* a single cofix reduces when it is the scrutinee of a match *)
Elpi Query lp:{{
  sigma Term Stack Reduct\
    whd {{ match ones' with SCons h t => h end }} [] Term Stack,
    unwind Term Stack Reduct,
    coq.unify-eq Reduct {{ 1 }} ok
}}.

(* a mutual cofix reduces when it is the scrutinee of a match, for every
   focused component, not just the first *)
Elpi Query lp:{{
  sigma Term Stack Reduct\
    whd {{ match zeros with SCons h t => h end }} [] Term Stack,
    unwind Term Stack Reduct,
    coq.unify-eq Reduct {{ 0 }} ok
}}.

Elpi Query lp:{{
  sigma Term Stack Reduct\
    whd {{ match ones with SCons h t => h end }} [] Term Stack,
    unwind Term Stack Reduct,
    coq.unify-eq Reduct {{ 1 }} ok
}}.

(* Same, for the binders of a cofix: [Q], the type of [y], is shifted by the
   cofix's own binder [f] and its extra argument [n]. *)
Definition sprop_before_cofix (P : SProp) (Q : Type) (q : Q) : nat -> stream :=
  cofix f (n : nat) : stream := (fun y : Q => ones') q.

Elpi Query lp:{{
  coq.locate "sprop_before_cofix" (const C),
  coq.env.const C (some Body) _,
  coq.typecheck-relevance Body Body1,
  coq.env.add-const "sprop_after_cofix" Body1 _ @transparent! _.
}}.

