From elpi.apps Require Import derive.isK derive.projK.

Set Universe Polymorphism.

Module ProjK_IsK.

Inductive Sum (A B : Type) := InL : A -> Sum A B | InR : B -> Sum A B.
Elpi derive Sum.
Redirect "tmp" Check Sum_is_InL : forall A B : Type, Sum A B -> bool.
Redirect "tmp" Check Sum_is_InR : forall A B : Type, Sum A B -> bool.
Redirect "tmp" Check Sum_projInL1 : forall A B : Type, A -> Sum A B -> A.
Redirect "tmp" Check Sum_projInR1 : forall A B : Type, B -> Sum A B -> B.

End ProjK_IsK.

Unset Universe Polymorphism.