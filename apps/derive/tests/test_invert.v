From elpi.apps Require Import derive.invert.
From elpi.apps.derive.tests Require Import test_derive_corelib.

Inductive test A : bool -> Type :=
  K1 : test true
| K2 : forall x, A -> test (negb x) -> test (negb (negb x)).

Elpi derive.invert test.

Redirect "tmp" Check test_inv : Type -> bool -> Type.
Redirect "tmp" Check K1_inv : forall A b, b = true -> test_inv A b.
Redirect "tmp" Check K2_inv : forall A b, forall x, A -> test_inv A (negb x) -> b = negb (negb x) -> test_inv A b.

Inductive listR A PA : list A -> Type :=
  | nilR : listR (@nil A)
  | consR : forall a : A, PA a -> forall xs : list A, listR xs -> listR (cons a xs).

Elpi derive.invert listR.
Print listR_inv.

Module Coverage.
Import test_derive_corelib.Coverage.

Elpi derive.invert empty.
Fail Elpi derive.invert mempty.
Elpi derive.invert unit.
Fail Elpi derive.invert munit.
Elpi derive.invert peano.
Fail Elpi derive.invert mpeano.
Elpi derive.invert option.
Fail Elpi derive.invert moption.
Elpi derive.invert pair.
Elpi derive.invert seq.
Elpi derive.invert box_peano.
Elpi derive.invert rose.
Elpi derive.invert rose_p.
Elpi derive.invert rose_o.
Fail Elpi derive.invert mtree.
Elpi derive.invert nest.
Elpi derive.invert w.
Elpi derive.invert vect.
Elpi derive.invert dyn.
Fail Elpi derive.invert zeta.
Elpi derive.invert beta.
Elpi derive.invert iota.
Elpi derive.invert large.
Elpi derive.invert prim_int.
Elpi derive.invert prim_float.
Elpi derive.invert prim_string.
Fail Elpi derive.invert fo_record.
Fail Elpi derive.invert pa_record.
Fail Elpi derive.invert pr_record.
Fail Elpi derive.invert dep_record.
Elpi derive.invert enum.
Fail Elpi derive.invert sigma_bool.
Fail Elpi derive.invert sigma_bool2.
Elpi derive.invert ord.
Elpi derive.invert ord2.
Elpi derive.invert val.
End Coverage.
