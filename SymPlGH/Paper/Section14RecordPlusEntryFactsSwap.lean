module

public import SymPlGH.Even.Direct.Route.RouteRailNatural

/-!
# The swap of a forward strand past a letter

A strand entering a letter from its right in the forward orientation, `[x, A] → [A, x]`, is read by the codes through
the transposed passages (the forward rail reads its strand with the two pairs of colours exchanged). Its swap reading
the strand blocks of the letter intertwines the passages of a code through its two words when the dual letter has its
gate square from the passage at the input to the passage at the output: the inverse of
the transposed gate square of the dual letter moves the code past the letter, the passage at the output contracts by
its unitarity, and its self-adjoint blocks give the other side (`swap_intertwines_of_dualGate`). In the datum this is
the naturality of the forward swap for a code (`EvenDatumCore.SwapGateDataF`, `EvenDatumCore.codeNatural_swapF`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped BigOperators Kronecker Matrix

section Swap

variable {X : Type} [Fintype X] {dim : ℕ → ℕ} {q p : ℕ} {hA hP : Blocks ℂ}
  {σa σb : ℕ → ℕ → ℕ → ℕ → ℂ} {z : Letter}

/-- **The swap of a forward strand past a letter intertwines the passages of a code through its two words**: if the code passes the letter by `hP`, the strand at the output by the transposed passage `σa`
and the strand at the input by the transposed passage `σb`, the dual letter has its gate square from `σb` to `σa`
with the mates of the blocks, and the swap reads the strand blocks `hA` of the letter, then the swap intertwines. -/
theorem swap_intertwines_of_dualGate (gate : LetterGate dim q p hA hP (z.1, !z.2) σb σa)
    (mateA : ∀ j i r s, hA (z.1, !z.2) j i r s = hA z i j s r) (mateP : ∀ j i r s, hP (z.1, !z.2) j i r s = hP z i j s r)
    (ua : UnitaryPassage q p σa) (ub : UnitaryPassage q p σb) (atom : X ≃ Fin p) {d qi qo : ℕ} (hd : dim z.1 = d)
    (hi : qi = q) (ho : qo = q)
    (Zb : X → X → Matrix (Fin d) (Fin d) ℂ) (hZ : ∀ l c (i j : Fin d), Zb l c i j = hP z (atom l) (atom c) i j)
    (Rout : X → X → Matrix (Fin qo) (Fin qo) ℂ) (Rin : X → X → Matrix (Fin qi) (Fin qi) ℂ)
    (hRout : ∀ t l (f x : Fin qo), Rout t l f x = σa f (atom t) (atom l) x)
    (hRin : ∀ l' t (f x : Fin qi), Rin l' t f x = σb f (atom l') (atom t) x)
    (F : Matrix (Fin qo × (Fin d × Unit)) (Fin d × (Fin qi × Unit)) ℂ)
    (hF : ∀ (m : Fin qo) (a' a : Fin d) (i : Fin qi), F (m, (a', ())) (a, (i, ())) = hA z i m a' a) (l' l : X) :
    (∑ t, Rout t l ⊗ₖ (Zb l' t ⊗ₖ (1 : Matrix Unit Unit ℂ))) * F =
      F * (∑ t, Zb t l ⊗ₖ (Rin l' t ⊗ₖ (1 : Matrix Unit Unit ℂ))) := by
  subst d qi qo
  ext ⟨o0, o1, ⟨⟩⟩ ⟨i0, i1, ⟨⟩⟩
  have hL : ((∑ t, Rout t l ⊗ₖ (Zb l' t ⊗ₖ (1 : Matrix Unit Unit ℂ))) * F) (o0, (o1, ())) (i0, (i1, ())) =
      (∑ t : X, ∑ x : Fin q, σa o0 (atom t) (atom l) x •
        (letterBlockMatrix dim hP z (atom l') (atom t) * letterBlockMatrix dim hA z i1 x) :
        Matrix (Fin (dim z.1)) (Fin (dim z.1)) ℂ) o1 i0 := by
    simp only [Matrix.mul_apply, Matrix.sum_apply, Matrix.smul_apply, Matrix.kroneckerMap_apply,
      Fintype.sum_prod_type, Fintype.sum_unique, Matrix.one_apply_eq, mul_one, hF, hRout, hZ, letterBlockMatrix,
      Matrix.of_apply, Finset.sum_mul, Finset.mul_sum, smul_eq_mul]
    conv_lhs => enter [2, x]; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    simp only [mul_assoc]
  have hR : (F * (∑ t, Zb t l ⊗ₖ (Rin l' t ⊗ₖ (1 : Matrix Unit Unit ℂ)))) (o0, (o1, ())) (i0, (i1, ())) =
      (∑ t : X, ∑ k : Fin q, σb k (atom l') (atom t) i1 •
        (letterBlockMatrix dim hA z k o0 * letterBlockMatrix dim hP z (atom t) (atom l)) :
        Matrix (Fin (dim z.1)) (Fin (dim z.1)) ℂ) o1 i0 := by
    simp only [Matrix.mul_apply, Matrix.sum_apply, Matrix.smul_apply, Matrix.kroneckerMap_apply,
      Fintype.sum_prod_type, Fintype.sum_unique, Matrix.one_apply_eq, mul_one, hF, hRin, hZ, letterBlockMatrix,
      Matrix.of_apply, Finset.mul_sum, smul_eq_mul]
    conv_lhs => enter [2, a]; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    conv_lhs => enter [2, t]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun a _ => ?_
    ring
  -- the contraction of the passage at the output by its unitarity
  have hcon : ∀ (v : Fin p) (k' : Fin q),
      ∑ t : X, ∑ x : Fin q, σa o0 (atom t) (atom l) x * σa x (atom t) v k' =
        if atom l = v ∧ o0 = k' then 1 else 0 := by
    intro v k'
    rw [← ua.iso (atom l) o0 v k']
    rw [show ∑ t : X, ∑ x : Fin q, σa o0 (atom t) (atom l) x * σa x (atom t) v k' =
        ∑ w : Fin p, ∑ x : Fin q, σa o0 w (atom l) x * σa x w v k' from
        atom.sum_comp (fun w : Fin p => ∑ x : Fin q, σa o0 w (atom l) x * σa x w v k')]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun w _ => ?_
    rw [ua.hermitian x w (atom l) o0]
  have key : (∑ t : X, ∑ x : Fin q, σa o0 (atom t) (atom l) x •
        (letterBlockMatrix dim hP z (atom l') (atom t) * letterBlockMatrix dim hA z i1 x) :
        Matrix (Fin (dim z.1)) (Fin (dim z.1)) ℂ) =
      ∑ t : X, ∑ k : Fin q, σb k (atom l') (atom t) i1 •
        (letterBlockMatrix dim hA z k o0 * letterBlockMatrix dim hP z (atom t) (atom l)) := by
    calc _ = ∑ t : X, ∑ x : Fin q, ∑ y : Fin p, ∑ x' : Fin q, ∑ v : Fin p, ∑ k' : Fin q,
          (σa o0 (atom t) (atom l) x * σa x (atom t) v k') • (star (σb i1 (atom l') y x') •
            (letterBlockMatrix dim hA z x' k' * letterBlockMatrix dim hP z y v)) := by
            refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun x _ => ?_
            rw [letterGate_dual_inverse gate mateA mateP ub (atom l') (atom t) i1 x]
            simp only [Finset.smul_sum, smul_smul]
            refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x' _ =>
              Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun k' _ => ?_
            ring_nf
      _ = ∑ y : Fin p, ∑ x' : Fin q, ∑ v : Fin p, ∑ k' : Fin q,
          (∑ t : X, ∑ x : Fin q, σa o0 (atom t) (atom l) x * σa x (atom t) v k') •
            (star (σb i1 (atom l') y x') • (letterBlockMatrix dim hA z x' k' * letterBlockMatrix dim hP z y v)) := by
            rw [sum_comm_22_mod]
            refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x' _ => ?_
            rw [sum_comm_22_mod]
            refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun k' _ => ?_
            simp only [Finset.sum_smul]
      _ = ∑ y : Fin p, ∑ x' : Fin q, star (σb i1 (atom l') y x') •
          (letterBlockMatrix dim hA z x' o0 * letterBlockMatrix dim hP z y (atom l)) := by
            refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x' _ => ?_
            simp only [hcon]
            rw [sum_delta_mixed' (atom l) o0
              (fun v k' => star (σb i1 (atom l') y x') •
                (letterBlockMatrix dim hA z x' k' * letterBlockMatrix dim hP z y v))]
      _ = ∑ y : Fin p, ∑ k : Fin q, σb k (atom l') y i1 •
          (letterBlockMatrix dim hA z k o0 * letterBlockMatrix dim hP z y (atom l)) := by
            refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x' _ => ?_
            rw [ub.hermitian i1 (atom l') y x']
      _ = _ := (atom.sum_comp (fun y : Fin p => ∑ k : Fin q, σb k (atom l') y i1 •
          (letterBlockMatrix dim hA z k o0 * letterBlockMatrix dim hP z y (atom l)))).symm
  rw [hL, hR, key]

end Swap

/-! ## The forward swap in the datum -/

namespace EvenDatumCore

variable {K' : Type} [Field K'] {e : K' →+* ℂ} {names : List ℕ} {dimOf : ℕ → ℕ}
  (C : EvenDatumCore K' e names dimOf)

/-- **The gate data of a swap of a forward strand past a letter, at a code of the datum**: numbered atoms of the code, the strand blocks `hA` and the code blocks `hP` of a letter `z` with their
mates on the dual letter, the passages `σa`, `σb` of the code through the strand at the two sources of the letter with
the gate square of the dual letter from `σb` to `σa`, both unitary; the code passes the letter `x` of the datum by
`hP`, the strand `aout` at the output by the transposed passage `σa` and the strand `ain` at the input by the
transposed passage `σb`, and the table `G` of the swap `[x, ain] → [aout, x]` reads the strand blocks of `z`. -/
def SwapGateDataF (s : C.sorts) (x ain aout : Letter) (G : List ℕ → List ℕ → K') : Prop :=
  ∃ (p q : ℕ) (atom : C.family.X s ≃ Fin p) (dim : ℕ → ℕ) (z : Letter) (hA hP : Blocks ℂ)
    (σa σb : ℕ → ℕ → ℕ → ℕ → ℂ),
    dim z.1 = C.dim (C.lo x) ∧ C.dim (C.lo ain) = q ∧ C.dim (C.lo aout) = q ∧
    LetterGate dim q p hA hP (z.1, !z.2) σb σa ∧ (∀ j i r s, hA (z.1, !z.2) j i r s = hA z i j s r) ∧
    (∀ j i r s, hP (z.1, !z.2) j i r s = hP z i j s r) ∧ UnitaryPassage q p σa ∧ UnitaryPassage q p σb ∧
    (∀ l c (i j : Fin (C.dim (C.lo x))), passageBlock ((C.letterCarrier (C.lo x)).pass s) l c i j =
      hP z (atom l) (atom c) i j) ∧
    (∀ t l (f y : Fin (C.dim (C.lo aout))), passageBlock ((C.letterCarrier (C.lo aout)).pass s) t l f y =
      σa f (atom t) (atom l) y) ∧
    (∀ l' t (f y : Fin (C.dim (C.lo ain))), passageBlock ((C.letterCarrier (C.lo ain)).pass s) l' t f y =
      σb f (atom l') (atom t) y) ∧
    ∀ (m : Fin (C.dim (C.lo aout))) (a' a : Fin (C.dim (C.lo x))) (i : Fin (C.dim (C.lo ain))),
      e (G [m, a'] [a, i]) = hA z i m a' a

variable {C}

/-- **A forward swap with gate data intertwines the passages of the code through its two words**. -/
theorem wordIntertwines_swapF {s : C.sorts} {x ain aout : Letter} {G : List ℕ → List ℕ → K'}
    (data : C.SwapGateDataF s x ain aout G) :
    WordIntertwines (wordC (fun a => (C.letterCarrier a).pass s) [C.lo x, C.lo ain])
      (wordC (fun a => (C.letterCarrier a).pass s) [C.lo aout, C.lo x])
      (fun o i => e (G (idxList C.dim [C.lo aout, C.lo x] o) (idxList C.dim [C.lo x, C.lo ain] i))) := by
  obtain ⟨p, q, atom, dim, z, hA, hP, σa, σb, hd, hi, ho, gate, mA, mP, ua, ub, hZ, hRo, hRi, hF⟩ := data
  intro l' l
  rw [passageBlock_wordC_pair, passageBlock_wordC_pair]
  exact swap_intertwines_of_dualGate gate mA mP ua ub atom hd hi ho _ hZ _ _ hRo hRi _
    (fun m a' a i => hF m a' a i) l' l

/-- **A forward swap with gate data at every code is natural for every code**. -/
theorem codeNatural_swapF (k : Fin C.coupons) {x ain aout : Letter} (hw : C.couponWords k = ([x, ain], [aout, x]))
    (data : ∀ s, C.SwapGateDataF s x ain aout (C.couponTable k)) : C.CodeNatural k := by
  intro s
  show WordIntertwines (wordC (fun a => (C.letterCarrier a).pass s) ((C.couponWords k).1.map C.lo))
    (wordC (fun a => (C.letterCarrier a).pass s) ((C.couponWords k).2.map C.lo))
    (fun o i => e (C.couponTable k (idxList C.dim ((C.couponWords k).2.map C.lo) o)
      (idxList C.dim ((C.couponWords k).1.map C.lo) i)))
  rw [hw]
  exact wordIntertwines_swapF (data s)

end EvenDatumCore

end SymPlGH.Record.Direct
