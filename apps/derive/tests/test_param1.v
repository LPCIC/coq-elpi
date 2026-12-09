From elpi.apps Require Import derive.param1.

From elpi.apps.derive.tests Require Import test_derive_corelib.
Import test_derive_corelib.Coverage.

Module Coverage.

Elpi derive.param1 empty.
Elpi derive.param1 unit.
Elpi derive.param1 peano.
Elpi derive.param1 option.
Elpi derive.param1 pair.
Elpi derive.param1 seq.
Elpi derive.param1 box_peano.
Elpi derive.param1 rose.
Elpi derive.param1 rose_p.
Elpi derive.param1 rose_o.
Elpi derive.param1 nest.
Elpi derive.param1 w.
Elpi derive.param1 vect.
Elpi derive.param1 dyn.
Elpi derive.param1 zeta.
Elpi derive.param1 beta.
Elpi derive.param1 iota.
Elpi derive.param1 large.
Elpi derive.param1 prim_int.
Elpi derive.param1 prim_float.
Elpi derive.param1 prim_string.
Elpi derive.param1 fo_record.
Elpi derive.param1 pa_record.
Elpi derive.param1 pr_record.
Elpi derive.param1 dep_record.
Elpi derive.param1 enum.
(*
Elpi derive.param1 eq. (* done in param1.v *)
Elpi derive.param1 bool. (* done in param1.v *)
*)
Elpi derive.param1 is_zero.
Elpi derive.param1 sigma_bool.
Elpi derive.param1 sigma_bool2.
Elpi derive.param1 is_leq.
Elpi derive.param1 ord.
Elpi derive.param1 ord2.
Elpi derive.param1 val.
Elpi derive.param1 alias.
Elpi derive.param1 mempty.
Elpi derive.param1 munit.
Elpi derive.param1 mpeano.
Elpi derive.param1 moption.
Elpi derive.param1 mtree.

End Coverage.

Import Coverage.

Section Test.
Local Notation pred X := (X -> Type).

Redirect "tmp" Check is_empty : pred empty.
Redirect "tmp" Check is_unit : pred unit.
Redirect "tmp" Check is_peano : pred peano.
Redirect "tmp" Check is_option : forall A, pred A -> pred (option A).
Redirect "tmp" Check is_pair : forall A, pred A -> forall B, pred B -> pred (pair A B).
Redirect "tmp" Check is_seq : forall A, pred A -> pred (seq A).
Redirect "tmp" Check is_rose : forall A, pred A -> pred (rose A).
Redirect "tmp" Check is_nest : forall A, pred A -> pred (nest A).
Redirect "tmp" Check is_w : forall A, pred A -> pred (w A).
Redirect "tmp" Check is_vect : forall A, pred A -> forall i, is_peano i -> pred (vect A i).
Redirect "tmp" Check is_dyn : pred dyn.
Redirect "tmp" Check is_zeta : forall A, pred A -> pred (zeta A).
Redirect "tmp" Check is_beta : forall A, pred A -> pred (beta A).
Redirect "tmp" Check is_iota : pred iota.
Redirect "tmp" Check is_large : pred large.
Redirect "tmp" Check is_prim_int : pred prim_int.
Redirect "tmp" Check is_prim_float : pred prim_float.
Redirect "tmp" Check is_fo_record : pred fo_record.
Redirect "tmp" Check is_pa_record : forall A, pred A -> pred (pa_record A).
Redirect "tmp" Check is_pr_record : forall A, pred A -> pred (pr_record A).
Redirect "tmp" Check is_enum : pred enum.
Redirect "tmp" Check is_ord : forall (p : peano) (pa : is_peano p), pred (ord p).
Redirect "tmp" Check is_ord2 : forall (p : peano) (pa : is_peano p), pred (ord2 p).
Redirect "tmp" Check is_val : pred val.
Redirect "tmp" Check is_alias : pred alias.

Redirect "tmp" Check is_mempty : pred mempty.
Redirect "tmp" Check is_mempty' : pred mempty'.
Redirect "tmp" Check is_munit : pred munit.
Redirect "tmp" Check is_munit' : pred munit'.
Redirect "tmp" Check is_moption : forall A, pred A -> pred (moption A).
Redirect "tmp" Check is_moption' : forall A, pred A -> pred (moption' A).
Redirect "tmp" Check is_mpeano : pred mpeano.
Redirect "tmp" Check is_mpeano' : pred mpeano'.
Redirect "tmp" Check is_mtree : forall A, pred A -> pred (mtree A).
Redirect "tmp" Check is_mforest : forall A, pred A -> pred (mforest A).

End Test.

(* other tests by Cyril *)
Set Uniform Inductive Parameters.

Module OtherTests.

Elpi derive.param1 unit.
Elpi derive.param1 nat.

Inductive fin : nat -> Type :=
    FO : fin 0 | FS : forall n : nat, fin n -> fin (S n).
Elpi derive.param1 fin.
 
Fixpoint fin_length  n (v : fin n) :=
  match v with FO => 0 | FS _ w => S (fin_length _ w) end.

Elpi derive.param1 fin_length.

Inductive vec (A : Type) : nat -> Type :=
    vnil : vec 0 | vcons : A -> forall n : nat, vec n -> vec (S n).
Elpi derive.param1 vec.

Fixpoint vec_length (A : Type) n (v : vec A n) :=
  match v with vnil _ => 0 | vcons _ _ _ w => S (vec_length _ _ w) end.
Elpi derive.param1 vec_length.
Elpi derive.param1 list.
Elpi derive.param1 is_list.

Fixpoint plus' m n := match n with 0 => m | S n => S (plus' m n) end.
Elpi derive.param1 plus'.
Elpi derive.param1 plus.
Elpi derive.param1 prod.
Elpi derive.param1 fst.
Elpi derive.param1 snd.
Elpi derive.param1 Nat.divmod.
Elpi derive.param1 Nat.div.

Definition test m n p q r := m + n + p + q + r.
Elpi derive.param1 test.

Definition vec_length_type := forall (A : Type) (n : nat), vec A n -> nat.

Elpi derive.param1 vec_length_type.

Definition vec_length_rec (vec_length : vec_length_type)
  (A : Type) n (v : vec A n) :=
  match v with vnil _ => 0 | vcons _ _ _ w => S (vec_length _ _ w) end.
Elpi derive.param1 vec_length_rec.

Redirect "tmp" Elpi Query derive.param1 lp:{{ reali {{O}} Y }}.
Redirect "tmp" Elpi Query derive.param1 lp:{{ reali {{S (S 0)}} Y }}.

Definition nat2nat := nat -> nat.
Definition nat2nat2nat := nat -> nat -> nat.
Elpi derive.param1 nat2nat.
Elpi derive.param1 nat2nat2nat.
Elpi derive.param1 pred.

Redirect "tmp" Check (is_pred : is_nat2nat pred).

Fixpoint predn n := match n with 0 => 0 | S n => S (predn n) end.

Elpi derive.param1 predn.

Redirect "tmp" Check (is_predn : is_nat2nat predn).
Redirect "tmp" Check (is_add : is_nat2nat2nat plus).

Fixpoint quasidn n m := S (match n with 0 => m | S n => S (quasidn n m) end).
Elpi derive.param1 quasidn. 

Fixpoint weirdn n := match n with S (S n) => S (weirdn n) | _ => 0 end.
Elpi derive.param1 weirdn.

Inductive bla : nat -> Type := Bla : nat -> bla 0 | Blu n : bla n -> bla 1.
Elpi derive.param1 bla.

Redirect "tmp" Elpi Query derive.param1 lp:{{ coq.TC.db-for {coq.term->gref {{@reali_db}}} PDb }}.

#[warning="-non-recursive"]
Fixpoint silly (n : nat) := n.
Elpi derive.param1 silly.

(* issue #262 *)
Definition foo (a : unit) : unit :=
  let b := a in
  a.

Elpi derive.param1 foo.

(* issue #266 *)
Elpi derive.param1 option.

Definition upair : Set := unit * unit.
Elpi derive.param1 upair.
Definition uplist := list upair.
Elpi derive.param1 uplist.
Elpi Print derive.param1 "elpi.apps.derive.tests/derive.param1".
#[warning="-non-recursive"]
Fixpoint bar (pl : uplist) (id : unit) : option unit := None unit.
Elpi derive.param1 bar.

Fixpoint nat_eq (n m : nat) {struct n} : bool :=
  match n, m with
  | O, O => true
  | S a, S b => nat_eq a b
  | _, _ => false
  end.

Elpi derive.param1 nat_eq.

Inductive Acc {A : Type} (R : A -> A -> Prop) | (x : A) : Prop :=
    Acc_intro : (forall y : A, R y x -> Acc y) -> Acc x.
Elpi derive.param1 Acc.

Inductive a := ka with b := kb.
Elpi derive.param1 a.
Inductive c := kc : a -> kb = kb -> c.
Elpi derive.param1 c.

End OtherTests.

Module MutualCoreTests.

Import test_derive_corelib.Coverage.
Import test_derive_corelib.Mutual.Dependency.

Local Notation pred X := (X -> Type).

Elpi derive.param1 mempty.
Redirect "tmp" Check is_mempty : pred mempty.
Redirect "tmp" Check is_mempty' : pred mempty'.

Elpi derive.param1 munit.
Redirect "tmp" Check is_munit : pred munit.
Redirect "tmp" Check is_munit' : pred munit'.

Elpi derive.param1 mpeano.
Redirect "tmp" Check is_mpeano : pred mpeano.
Redirect "tmp" Check is_mpeano' : pred mpeano'.

Elpi derive.param1 moption.
Redirect "tmp" Check is_moption : forall A, pred A -> pred (moption A).
Redirect "tmp" Check is_moption' : forall A, pred A -> pred (moption' A).

Elpi derive.param1 mtree.
Redirect "tmp" Check is_mtree : forall A, pred A -> pred (mtree A).
Redirect "tmp" Check is_mforest : forall A, pred A -> pred (mforest A).

Elpi derive.param1 a.
Elpi derive.param1 c.
Redirect "tmp" Check is_c : pred c.

End MutualCoreTests.

Module MutualCoreNonFirst.

  Local Definition pred (X : Type) := X -> Type.

  Import test_derive_corelib.Mutual.Tree.

  Elpi derive.param1 forest.

  Redirect "tmp" Check is_tree : pred tree.
  Redirect "tmp" Check is_forest : pred forest.
  Redirect "tmp" Check is_node : forall f, is_forest f -> is_tree (node f).
  Redirect "tmp" Check is_empty : is_forest empty.
  Redirect "tmp" Check is_cons : forall t, is_tree t -> forall f, is_forest f -> is_forest (cons t f).
  Redirect "tmp" Elpi Query derive.param1 lp:{{
    reali (global {{:gref tree}}) _,
    reali (global {{:gref forest}}) _
  }}.
End MutualCoreNonFirst.

Module MutualMetaFirst.
  

  Local Definition pred (X : Type) := X -> Type.

  Import test_derive_corelib.Mutual.Tree.

  Elpi derive.param1 tree.

  Redirect "tmp" Check is_tree : pred tree.
  Redirect "tmp" Check is_forest : pred forest.
  Redirect "tmp" Elpi Query derive.param1 lp:{{
    reali (global {{:gref tree}}) _,
    reali (global {{:gref forest}}) _
  }}.
End MutualMetaFirst.

(* the translation of a coinductive type is coinductive *)
Module CoInductiveTranslation.
  CoInductive stream := SCons (n : peano) (s : stream).
  Elpi derive.param1 stream.
  CoInductive sa := SA (n : peano) (b : sb) with sb := SB (a : sa).
  Elpi derive.param1 sa.
  Elpi Query derive.param1 lp:{{
    std.forall ["is_stream", "is_sa", "is_sb"] (n\ sigma I\
      coq.locate n (indt I), coq.env.indt I ff _ _ _ _ _)
  }}.
End CoInductiveTranslation.

(* non uniform parameters of a mutual block are translated as indexes *)
Module MutualNonUniform.
  Unset Uniform Inductive Parameters.
  Inductive na (A : Type) : Type := NA (b : nb (seq A)) | NE
  with nb (A : Type) : Type := NB (a : na A).
  Elpi derive.param1 na.

  Redirect "tmp" Check is_NA : forall A PA b, is_nb (seq A) (is_seq A PA) b -> is_na A PA (NA A b).
  Redirect "tmp" Check is_NB : forall A PA a, is_na A PA a -> is_nb A PA (NB A a).
End MutualNonUniform.
