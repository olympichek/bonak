Set Warnings "-notation-overridden".
From Bonak.Lib Require Import Logic Tactics Equiv.
Import Logic.EqNotations.

Polymorphic Definition idToEquiv@{u w | u < w} {A B: Type@{u}}
  (e: @eq@{w} Type@{u} A B): Equiv@{u u} A B :=
  match e in _ = C return Equiv@{u u} A C with
  | eq_refl => qinvEquiv (fun a: A => a) (fun a: A => a)
      (fun _ => eq_refl) (fun _ => eq_refl)
  end.

Polymorphic Axiom univalence@{u w | u < w}:
  forall A B: Type@{u}, @IsEquiv@{w u} _ _ (@idToEquiv@{u w} A B).

Polymorphic Definition uaEquiv (A B: Type): Equiv (A = B) (Equiv A B) :=
  {| eqvFun := @idToEquiv A B; eqvIsEquiv := univalence A B |}.

Polymorphic Definition ua {A B: Type} (e: Equiv A B): A = B := invEq (uaEquiv A B) e.

Polymorphic Lemma idToEquivRew {A B: Type} (e: A = B) (a: A):
  idToEquiv e a = rew [fun T: Type => T] e in a.
Proof.
  now destruct e.
Qed.

Polymorphic Lemma uaRew {A B: Type} (e: Equiv A B) (a: A):
  rew [fun T: Type => T] (ua e) in a = e a.
Proof.
  rewrite <- idToEquivRew.
  now exact (f_equal (fun E: Equiv A B => E a) (secEq (uaEquiv A B) e)).
Qed.

(** Induction on equivalences. *)

Polymorphic Definition equivInd {A: Type}
  (P: forall B: Type, Equiv A B -> Type) (h: P A idEquiv)
  {B: Type} (e: Equiv A B): P B e.
Proof.
  refine (rew [P B] (secEq (uaEquiv A B) e) in _).
  change (P B (idToEquiv (ua e))).
  generalize (ua e). intros p. destruct p. now exact h.
Defined.
