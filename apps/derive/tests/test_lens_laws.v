
From elpi.apps Require Import derive derive.lens_laws.

From elpi.apps Require Import test_derive_corelib test_lens.

Import test_derive_corelib.Coverage.
Import test_lens.Coverage.

(* coverage *)
Module Coverage.
Elpi derive.lens_laws fo_record.
Elpi derive.lens_laws pa_record.
Elpi derive.lens_laws pr_record.
Fail Elpi derive.lens_laws dep_record.
Fail Elpi derive.lens_laws sigma_bool.
End Coverage.

Import Coverage.

Redirect "tmp" Check _f1_view_set : view_set _f1.
Redirect "tmp" Check _f2_view_set : view_set _f2.
Redirect "tmp" Check _f3_view_set : forall A, view_set (_f3 A).
Redirect "tmp" Check _f4_view_set : forall A, view_set (_f4 A).
Redirect "tmp" Check _pf3_view_set : forall A, view_set (_pf3 A).
Redirect "tmp" Check _pf4_view_set : forall A, view_set (_pf4 A).

Redirect "tmp" Check _f1_set_set : set_set _f1.
Redirect "tmp" Check _f2_set_set : set_set _f2.
Redirect "tmp" Check _f3_set_set : forall A, set_set (_f3 A).
Redirect "tmp" Check _f4_set_set : forall A, set_set (_f4 A).
Redirect "tmp" Check _pf3_set_set : forall A, set_set (_pf3 A).
Redirect "tmp" Check _pf4_set_set : forall A, set_set (_pf4 A).

Redirect "tmp" Check _f1_set_view : set_view _f1.
Redirect "tmp" Check _f2_set_view : set_view _f2.
Redirect "tmp" Check _f3_set_view : forall A, set_view (_f3 A).
Redirect "tmp" Check _f4_set_view : forall A, set_view (_f4 A).
Redirect "tmp" Check _pf3_set_view : forall A, set_view (_pf3 A).
Redirect "tmp" Check _pf4_set_view : forall A, set_view (_pf4 A).

Redirect "tmp" Check _f1_f2_exchange : exchange _f1 _f2.
Redirect "tmp" Check _f2_f1_exchange : exchange _f2 _f1.
Redirect "tmp" Check _f3_f4_exchange : forall A, exchange (_f3 A) (_f4 A).
Redirect "tmp" Check _f4_f3_exchange : forall A, exchange (_f4 A) (_f3 A).
Redirect "tmp" Check _pf3_pf4_exchange : forall A, exchange (_pf3 A) (_pf4 A).
Redirect "tmp" Check _pf4_pf3_exchange : forall A, exchange (_pf4 A) (_pf3 A).

Module LensLawsMutual.
  From elpi.apps Require Import derive.lens_laws.

  Import test_derive_corelib.Mutual.Tree.

  (* the laws are stated for the lenses derive.lens generated, and
     derive.lens does not support mutual inductives *)
  Fail Elpi derive.lens_laws tree.
  Fail #[only(lens_laws)] derive tree.
End LensLawsMutual.

