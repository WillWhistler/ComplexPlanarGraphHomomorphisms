module

public import SymPlGH.Paper.Section14WrapCrossGateWordTyped

/-!
# The typed nested read cups of a string factor at matched slots (Lemma 14.51)

In the proof of Lemma 14.51 the map `Ω` of a wrap is injective: the cup of a numbered letter between a summand and its
image under the matching is a nonzero multiple of an isometry. At a crossing wrap by a string the nested read cups of
the string stand in the gate. Their typed image at a right lift `κ` is again nested read cups (`bandCupE`), of the typed
read cups of the letters, the letter numbered `k` (from the outside in) at the lift `κ` moved back by the dual letters
outside it (`bandLifts`, `sigma_typedImage_bandCupE`), the output word of nested cups having the trivial permutation.
So, when the typed read cups are forced up to their reader layers and factor at labels whose two readers read the same
number, at labels whose readers of the letter numbered `k` read `ns k` the readers of the output of the typed nested
cups at the slots `bandCupPos` factor through them (`typed_bandCupE_fac`).

* `BandCupsReads`: the readers of the read cup of the letter numbered `k` read `ns k`;
* `sigma_typedImage_bandCupE`: **the typed nested cups are the nested typed cups**;
* `typed_bandCupE_fac`: **the typed nested cups factor at matched slots**.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.Evaluation.Odd.Record SymPlGH.Paper.StepsDiscs
open PlanarCounting.Statement (ExactFieldPresentation)

section Reads

variable {n : ℕ} {S : CouponSignature n} {G : Type} {readers : Fin n → ℕ} {ι : Type} {fa fb : ι → Fin n}
  (rc : ∀ x, Expr S [] [fa x, fb x])

/-- **The readers of the read cups of a string read given numbers**: at labels `ν` of the nested read cups, every
reader of the read cup of the letter numbered `k` (from the outside in) reads `ns k`. -/
def BandCupsReads : (Xs : List ι) → (ℕ → ℕ) → Expr.Labels G readers (bandCupE rc Xs) → Prop
  | [], _, _ => True
  | [x], ns, ν => CrossAllReads (ns 0) (rc x) ν
  | x :: x' :: X, ns, ν =>
      CrossAllReads (ns 0) (rc x) ν.2.1 ∧ BandCupsReads (x' :: X) (fun k => ns (k + 1)) ν.2.2.2.2.2.1

/-- Every reader reading `j` passes to an expression with the same reader slots and the same reader values. -/
theorem crossAllReads_of_vals {n' : ℕ} {S' : CouponSignature n'} {readers' : Fin n' → ℕ} {u v : List (Fin n)}
    {u' v' : List (Fin n')} {e : Expr S u v} {e' : Expr S' u' v'} {ℓ : Expr.Labels G readers e}
    {ℓ' : Expr.Labels G readers' e'} (hs : readSlots e' = readSlots e) (hv : labelVals e' ℓ' = labelVals e ℓ)
    {j : ℕ} (h : CrossAllReads j e ℓ) : CrossAllReads j e' ℓ' := by
  intro m hm
  have := h m (by rw [← hs]; exact hm)
  unfold valsAt at this ⊢
  rw [hv]
  exact this

variable {n' : ℕ} {S' : CouponSignature n'} {readers' : Fin n' → ℕ} {ι' : Type} {fa' fb' : ι' → Fin n'}
  (rc' : ∀ p, Expr S' [] [fa' p, fb' p]) (g : ι' → ι)

/-- The arities of nested read cups with read cups of the same arities. -/
theorem arity_bandCupE_map (harity : ∀ p, Expr.arity (rc' p) = Expr.arity (rc (g p))) :
    ∀ Ys : List ι', Expr.arity (bandCupE rc' Ys) = Expr.arity (bandCupE rc (Ys.map g))
  | [] => rfl
  | [p] => harity p
  | p :: p' :: P => by
      have ih := arity_bandCupE_map harity (p' :: P)
      change _ = Expr.arity (bandCupE rc (g p :: g p' :: P.map g))
      change _ = Expr.arity (bandCupE rc (g p' :: P.map g)) at ih
      simp only [bandCupE, Expr.arity, harity p, ih]

/-- **The readers of nested read cups read given numbers at labels with the same reader values** as labels of nested
read cups with the same reader slots and arities. -/
theorem bandCupsReads_transfer (harity : ∀ p, Expr.arity (rc' p) = Expr.arity (rc (g p)))
    (hslots : ∀ p, readSlots (rc' p) = readSlots (rc (g p))) :
    ∀ (Ys : List ι') (Xs : List ι) (_ : Ys.map g = Xs) (ns : ℕ → ℕ) (ν : Expr.Labels G readers (bandCupE rc Xs))
      (ν' : Expr.Labels G readers' (bandCupE rc' Ys)),
      labelVals (bandCupE rc' Ys) ν' = labelVals (bandCupE rc Xs) ν → BandCupsReads rc Xs ns ν →
      BandCupsReads rc' Ys ns ν'
  | [], _, _, _, _, _, _, _ => trivial
  | [p], _, h, ns, ν, ν', hv, hr => by
      subst h
      exact crossAllReads_of_vals (hslots p) hv hr
  | p :: p' :: P, _, h, ns, ν, ν', hv, hr => by
      subst h
      have h1 := labelVals_comp_eq (harity p) hv
      have h2 := labelVals_tensor_eq
        (show Expr.arity (Expr.id (S := S') [fa' p]) = Expr.arity (Expr.id (S := S) [fa (g p)]) from rfl) h1.2
      have h3 := labelVals_tensor_eq (arity_bandCupE_map rc rc' g harity (p' :: P)) h2.2
      exact ⟨crossAllReads_of_vals (hslots p) h1.1 hr.1,
        bandCupsReads_transfer harity hslots (p' :: P) _ rfl _ _ _ h3.1 hr.2⟩

end Reads

section Forced

variable {L : ExactFieldPresentation} {R : RecordDatum L} (laws : R.Laws) {ι : Type} {fa fb : ι → Fin R.letters}
  (rc : ∀ x, OExpr R.signature [] [fa x, fb x])

/-- Nested read cups of read cups forced up to their reader layers are forced up to their reader layers. -/
theorem forcedR_bandCupE (hF : ∀ x, ForcedR R laws (rc x)) : ∀ Xs : List ι, ForcedR R laws (bandCupE rc Xs)
  | [] => trivial
  | [x] => hF x
  | x :: x' :: X => Or.inl ⟨hF x, trivial, forcedR_bandCupE hF (x' :: X), trivial⟩

/-- **The top labels of the nested cups of the rests of a string are `1`** at consistent labels, the read cups being
forced up to their reader layers. -/
theorem bandCupsTop_of_forcedR (hF : ∀ x, ForcedR R laws (rc x)) :
    ∀ (Xs : List ι) (ν : Expr.Labels R.Perms R.readerCount (bandCupE rc Xs)),
      R.ConsistentNode laws (bandCupE rc Xs) ν → BandCupsTop rc Xs ν
  | [], _, _ => trivial
  | [_], _, _ => trivial
  | _ :: x' :: X, ν, hc =>
      ⟨by
        rw [← R.topLabel_eq_top]
        exact forcedR_topLabel _ (forcedR_bandCupE laws rc hF (x' :: X)) _ hc.2.1.2.1.1,
        bandCupsTop_of_forcedR hF (x' :: X) _ hc.2.1.2.1.1⟩

/-- **The read cup of every letter factors at its slots** when the read cups factor at labels whose readers read one
number and the readers of the letter numbered `k` read `ns k`. -/
theorem bandCupsFac_of_reads :
    ∀ (Xs : List ι), (∀ x ∈ Xs, ∀ (j : ℕ) (ℓ : Expr.Labels R.Perms R.readerCount (rc x)),
      R.ConsistentNode laws (rc x) ℓ → CrossAllReads j (rc x) ℓ →
      CrossFac (R.selAtO laws [fa x, fb x] (optPos [some j, some j])) (R.unitOf laws (rc x) ℓ)) →
    ∀ (ns : ℕ → ℕ) (ν : Expr.Labels R.Perms R.readerCount (bandCupE rc Xs)),
      R.ConsistentNode laws (bandCupE rc Xs) ν → BandCupsReads rc Xs ns ν → BandCupsFac laws rc Xs ns ν
  | [], _, _, _, _, _ => trivial
  | [x], hF, ns, ν, hc, hr => hF x List.mem_cons_self (ns 0) ν hc hr
  | x :: x' :: X, hF, ns, ν, hc, hr =>
      ⟨hF x List.mem_cons_self (ns 0) ν.2.1 hc.1 hr.1,
        bandCupsFac_of_reads (x' :: X) (fun y hy => hF y (List.mem_cons_of_mem _ hy)) _ _ hc.2.1.2.1.1 hr.2⟩

end Forced

section Typed

variable {L : ExactFieldPresentation} {R : RecordDatum L} {n : ℕ} {S : CouponSignature n} {H : Type} [Group H]
  {ι : Type}

/-- The typed left letter of the read cup of a letter at a right lift. -/
def bandCupTL (T : LiftedLetters R n H) (fa fb : ι → Fin n) (p : ι × H) : Fin R.letters :=
  T.lo (leftLift T.σ [fa p.1, fb p.1] p.2) (fa p.1)

/-- The typed right letter of the read cup of a letter at a right lift. -/
def bandCupTR (T : LiftedLetters R n H) (fa fb : ι → Fin n) (p : ι × H) : Fin R.letters :=
  T.lo (T.σ (fa p.1) * leftLift T.σ [fa p.1, fb p.1] p.2) (fb p.1)

/-- **The letters of a string with the right lifts of their read cups** in the typed nested cups at the right lift
`κ`: the letter numbered `k` at `κ` moved back by the dual letters of the letters before it. -/
def bandLifts (T : LiftedLetters R n H) (fb : ι → Fin n) : H → List ι → List (ι × H)
  | _, [] => []
  | κ, x :: X => (x, κ) :: bandLifts T fb (leftLift T.σ [fb x] κ) X

theorem map_fst_bandLifts (T : LiftedLetters R n H) (fb : ι → Fin n) :
    ∀ (κ : H) (Y : List ι), (bandLifts T fb κ Y).map Prod.fst = Y
  | _, [] => rfl
  | κ, x :: X => by simp [bandLifts, map_fst_bandLifts T fb _ X]

theorem length_bandLifts (T : LiftedLetters R n H) (fb : ι → Fin n) (κ : H) (Y : List ι) :
    (bandLifts T fb κ Y).length = Y.length := by
  rw [← List.length_map (f := Prod.fst), map_fst_bandLifts]

theorem fst_mem_of_mem_bandLifts (T : LiftedLetters R n H) (fb : ι → Fin n) (κ : H) (Y : List ι) (p : ι × H)
    (hp : p ∈ bandLifts T fb κ Y) : p.1 ∈ Y := by
  have h := List.mem_map_of_mem (f := Prod.fst) hp
  rwa [map_fst_bandLifts] at h

variable {T : LiftedLetters R n H}
  {mat : ∀ k, Matrix (WordIdx T.dim (S.output k)) (WordIdx T.dim (S.input k)) L.K} (I : T.CouponImage mat)
  {fa fb : ι → Fin n} (rc : ∀ x, OExpr S [] [fa x, fb x]) (hrc : ∀ x, Expr.Untwisted T.σ (rc x))

/-- **The typed read cup of a letter at a right lift.** -/
def bandCupTRC : ∀ p : ι × H, OExpr R.signature [] [bandCupTL T fa fb p, bandCupTR T fa fb p] :=
  fun p => LiftedLetters.typedImage I p.2 (rc p.1) (hrc p.1)

omit [Group H] in
theorem wordPerm_bandCupW {H : Type} [Group H] (σ : Fin n → H) (hmate : ∀ x, σ (fb x) = (σ (fa x))⁻¹) :
    ∀ Y : List ι, wordPerm σ (bandCupW fa fb Y) = 1
  | [] => rfl
  | x :: X => by
      simp only [bandCupW, wordPerm_append, wordPerm_cons, wordPerm_nil, wordPerm_bandCupW σ hmate X, hmate,
        one_mul, mul_one, inv_mul_cancel]

set_option maxHeartbeats 1600000 in
/-- **The typed nested read cups of a string are the nested typed read cups** (Lemma 14.51), each letter at the right
lift of its read cup, the dual letters being of the inverse permutations. -/
theorem sigma_typedImage_bandCupE (hmate : ∀ x, T.σ (fb x) = (T.σ (fa x))⁻¹) :
    ∀ (Y : List ι) (κ : H) (h : Expr.Untwisted T.σ (bandCupE rc Y)),
      (⟨_, _, LiftedLetters.typedImage I κ (bandCupE rc Y) h⟩ : Σ u v, OExpr R.signature u v) =
        ⟨_, _, bandCupE (bandCupTRC I rc hrc) (bandLifts T fb κ Y)⟩
  | [], _, _ => rfl
  | [_], _, _ => rfl
  | x :: x' :: X, κ, h => by
      have IH := sigma_typedImage_bandCupE hmate (x' :: X) (leftLift T.σ [fb x] κ) h.2.2.1
      have hid1 : (⟨_, _, LiftedLetters.typedImage I (leftLift T.σ (bandCupW fa fb (x' :: X) ++ [fb x]) κ)
          (Expr.id [fa x]) h.2.1⟩ : Σ u v, OExpr R.signature u v) = ⟨_, _, Expr.id [bandCupTL T fa fb (x, κ)]⟩ := by
        refine sigma_id ?_
        show T.word [fa x] (leftLift T.σ [fa x] (leftLift T.σ (bandCupW fa fb (x' :: X) ++ [fb x]) κ)) =
          [bandCupTL T fa fb (x, κ)]
        simp only [LiftedLetters.word, bandCupTL, leftLift, wordPerm_append, wordPerm_bandCupW T.σ hmate,
          wordPerm_cons, wordPerm_nil, one_mul, mul_one, mul_inv_rev, mul_assoc]
      have hid2 : (⟨_, _, LiftedLetters.typedImage I κ (Expr.id [fb x]) h.2.2.2⟩ : Σ u v, OExpr R.signature u v) =
          ⟨_, _, Expr.id [bandCupTR T fa fb (x, κ)]⟩ := by
        refine sigma_id ?_
        show T.word [fb x] (leftLift T.σ [fb x] κ) = [bandCupTR T fa fb (x, κ)]
        simp only [LiftedLetters.word, bandCupTR, leftLift, wordPerm_cons, wordPerm_nil, one_mul, mul_inv_rev,
          ← mul_assoc, mul_inv_cancel]
      have hin := (sigma_typedImage_tensor I κ _ _ h.2.2).trans (sigma_tensor IH hid2)
      have hout := (sigma_typedImage_tensor I κ _ _ h.2).trans (sigma_tensor hid1 hin)
      exact sigma_comp rfl hout

variable (laws : R.Laws) (readers : Fin n → ℕ)

set_option maxHeartbeats 1600000 in
/-- **The typed nested read cups of a string factor at matched slots** (Lemma 14.51): when the typed read cups are
forced up to their reader layers and factor at labels whose readers read one number, at consistent labels of the typed
nested cups with the reader values of labels `ν` whose readers of the letter numbered `k` read `ns k`, the readers of
their output at the slots `bandCupPos` factor through them. -/
theorem typed_bandCupE_fac (hmate : ∀ x, T.σ (fb x) = (T.σ (fa x))⁻¹)
    (hF : ∀ x l, ForcedR R laws (LiftedLetters.typedImage I l (rc x) (hrc x))) (Y : List ι)
    (hfac : ∀ x ∈ Y, ∀ (l : H) (j : ℕ) (ℓ : Expr.Labels R.Perms R.readerCount (bandCupTRC I rc hrc (x, l))),
      R.ConsistentNode laws (bandCupTRC I rc hrc (x, l)) ℓ → CrossAllReads j (bandCupTRC I rc hrc (x, l)) ℓ →
      CrossFac (R.selAtO laws [bandCupTL T fa fb (x, l), bandCupTR T fa fb (x, l)] (optPos [some j, some j]))
        (R.unitOf laws (bandCupTRC I rc hrc (x, l)) ℓ))
    (κ : H) (h : Expr.Untwisted T.σ (bandCupE rc Y)) (ns : ℕ → ℕ)
    (ν : Expr.Labels R.Perms readers (bandCupE rc Y)) (hr : BandCupsReads rc Y ns ν) :
    ∀ ℓc, R.ConsistentNode laws (LiftedLetters.typedImage I κ (bandCupE rc Y) h) ℓc →
      labelVals (LiftedLetters.typedImage I κ (bandCupE rc Y) h) ℓc = labelVals (bandCupE rc Y) ν →
      CrossFac (R.selAtO laws (T.word (bandCupW fa fb Y) (leftLift T.σ (bandCupW fa fb Y) κ))
          (bandCupPos Y.length ns))
        (R.unitOf laws (LiftedLetters.typedImage I κ (bandCupE rc Y) h) ℓc) := by
  refine transfer_sigma (fun u v e => ∀ ℓ, R.ConsistentNode laws e ℓ →
      labelVals e ℓ = labelVals (bandCupE rc Y) ν →
      CrossFac (R.selAtO laws v (bandCupPos Y.length ns)) (R.unitOf laws e ℓ))
    (sigma_typedImage_bandCupE I rc hrc hmate Y κ h).symm ?_
  intro ℓ hc hv
  have hr' := bandCupsReads_transfer rc (bandCupTRC I rc hrc) Prod.fst
    (fun p => arity_typedImage I p.2 (rc p.1) (hrc p.1)) (fun p => readSlots_typedImage I p.2 (rc p.1) (hrc p.1))
    (bandLifts T fb κ Y) Y (map_fst_bandLifts T fb κ Y) ns ν ℓ hv hr
  have key := bandCupE_fac laws (bandCupTRC I rc hrc) (bandLifts T fb κ Y) ns ℓ hc
    (bandCupsTop_of_forcedR laws _ (fun p => hF p.1 p.2) _ ℓ hc)
    (bandCupsFac_of_reads laws _ _ (fun p hp j ℓ' hc' hr'' =>
      hfac p.1 (fst_mem_of_mem_bandLifts T fb κ Y p hp) p.2 j ℓ' hc' hr'') ns ℓ hc hr')
  rwa [length_bandLifts] at key

end Typed

end SymPlGH.Paper.Section14Record
