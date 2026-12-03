(** Transport of a map along equivalences of its domain and codomain.
    Mere surjectivity of the transported map is equivalent to mere
    surjectivity of the original one. *)
Set Warnings "-notation-overridden".
From Bonak.Lib Require Import Logic Tactics HSet SigT Equiv Truncation.
Set Universe Polymorphism.
Import Logic.EqNotations.
Unset Universe Minimization ToSet.

Module CompletionTransport (Tr: PropositionalTruncation).
  Import Tr.
  Module TF := TruncationFacts Tr.

  Section TransportMap.
  Context {S S' W W': Type} (eS: Equiv S' S) (eW: Equiv W' W) (c: S -> W).

  Definition transportMap (x: S'): W' := invEq eW (c (eS x)).

  Definition transportMapSurjective
    (surjective: forall y', merely {x': S' &T transportMap x' = y'}):
    forall y, merely {x: S &T c x = y}.
  Proof.
    intro y. refine (TF.trMap _ (surjective (invEq eW y))).
    intros [x' e]. exists (eS x').
    now exact (eq_sym (secEq eW (c (eS x'))) • (f_equal eW e • secEq eW y)).
  Defined.

  Definition surjectiveTransportMap
    (surjective: forall y, merely {x: S &T c x = y}):
    forall y', merely {x': S' &T transportMap x' = y'}.
  Proof.
    intro y'. refine (TF.trMap _ (surjective (eW y'))).
    intros [x e]. exists (invEq eS x).
    now exact (f_equal (fun s => invEq eW (c s)) (secEq eS x)
      • (f_equal (invEq eW) e • retEq eW y')).
  Defined.

  Definition transportMapSurjectiveEquiv:
    Equiv (forall y', merely {x': S' &T transportMap x' = y'})
      (forall y, merely {x: S &T c x = y}) :=
    qinvEquiv transportMapSurjective surjectiveTransportMap
      (fun _ => piHProp (fun y' => merelyProp _) _ _)
      (fun _ => piHProp (fun y => merelyProp _) _ _).

  End TransportMap.

  (** The fibers over a family of points are preserved when both maps into
      the common codomain are transported along equivalences. *)
  Definition transportMapCoverEquiv {S S' U U' W W': Type}
    (eS: Equiv S' S) (eU: Equiv U' U) (eW: Equiv W' W)
    (c: S -> W) (lift: U -> W):
    Equiv (forall y', merely {x': S' &T
      transportMap eS eW c x' = transportMap eU eW lift y'})
      (forall y, merely {x: S &T c x = lift y}).
  Proof.
    refine (qinvEquiv _ _ (fun _ => piHProp (fun _ => merelyProp _) _ _)
      (fun _ => piHProp (fun _ => merelyProp _) _ _)).
    - intros h y. refine (TF.trMap _ (h (invEq eU y))).
      intros [x e]. exists (eS x).
      now exact (eq_sym (secEq eW _) • f_equal eW e • secEq eW _
        • f_equal lift (secEq eU y)).
    - intros h y. refine (TF.trMap _ (h (eU y))).
      intros [x e]. exists (invEq eS x).
      now exact (f_equal (fun s => invEq eW (c s)) (secEq eS x)
        • f_equal (invEq eW) e).
  Defined.

  (** Transport existence of presentations along equivalences on both arguments. *)
  Definition transportPresentation {A B A' B': Type} (e: Equiv A' A)
    (u: Equiv B' B) (R: A -> B -> Type):
    Equiv (forall z: B', merely {a: A' &T R (e a) (u z)})
      (forall z: B, merely {a: A &T R a z}).
  Proof.
    simple refine (qinvEquiv _ _ _ _).
    - intros h z. refine (TF.trMap _ (h (invEq u z))). intros [a H].
      exists (e a). exact (rew [R (e a)] secEq u z in H).
    - intros h z. refine (TF.trMap _ (h (u z))). intros [a H].
      exists (invEq e a). exact (rew [fun b => R b (u z)] eq_sym (secEq e a) in H).
    - intro. now apply (piHProp (fun _ => merelyProp _)).
    - intro. now apply (piHProp (fun _ => merelyProp _)).
  Defined.
End CompletionTransport.
