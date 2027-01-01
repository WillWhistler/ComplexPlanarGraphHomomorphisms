module

public import SymPlGH.Evaluation.Ordinary.Record.Q.QCupBridge

@[expose] public section

attribute [local simp] Function.swap

/-!
# The four-copy comparison of a type Q record is determined at every exterior label

See Lemmas 17.26 and 17.27.

An expression is **determined with its value** at a pair of label paths (`DetV`) when its labelled evaluation at the
input path is its value at the local matrices at the output path and zero at the others. For label paths of walks
(`wiresPath`) this passes through compositions, identities, transports of words (`detV_castW`) and tensor products,
the output walks concatenating (`detV_tensorW`: when the output paths do not meet, a value vanishes). Reflections of
closed-left expressions determined at every exterior are determined (`detV_flip`).

The labelled four-copy expression of codes (`qCmpExpr`) is then determined at every exterior label `x` with its value
at the local matrices of `x` (`detV_qCmpExpr`, `lvalB_qCmpExpr_value`), when the first copy follows the walk `vsA`
from every exterior, the second and third copies follow the walk `vsB` from the exteriors `e₁ x` and `e₂ x`, the
cups and caps of the two rotations have as local matrices their blocks at the labels of the walk `vsB`
(`RotLocal`), the label after the second `L` from `e₁ x` and after the second `L U` from `e₂ x` are those after the
first `L` and the first `L U` from `x`, and the two walks agree on `U`.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

open SymPlGH.Evaluation.Odd.Record Strand LabelProp
open Matrix
open scoped Matrix BigOperators Kronecker

/-! ## Determination with the value along walks -/

section Wires

variable {n : ℕ} {Λ : Type} [Fintype Λ] [DecidableEq Λ] {dim : Fin n → ℕ} {K : Type} [CommRing K]
  {A : Type} {inp out : A → List (Fin n)}
  (blk : ∀ a, Path Λ (inp a) → Path Λ (out a) → Matrix (WordIdx dim (out a)) (WordIdx dim (inp a)) K)
  (M : ∀ a, Matrix (WordIdx dim (out a)) (WordIdx dim (inp a)) K)
  {G : Type} [_root_.Group G] [MulAction G Λ] {D' nC' : ℕ} [NeZero D'] (tagS : Fin D' → G) (codeS : Fin nC' → G)

/-- **An expression is determined with its value** at an input and an output label path: its labelled evaluation
at the input path is its value at the local matrices `M` at the output path and zero at the others. -/
abbrev DetV {u v : List (Fin n)} (e : PExpr A inp out u v) (p : Path Λ u) (q : Path Λ v) : Prop :=
  DetAt blk e p q (PExpr.value dim M e)

/-- Determined values compose. -/
theorem detV_comp {u v w : List (Fin n)} {e : PExpr A inp out u v} {f : PExpr A inp out v w} {p : Path Λ u}
    {q : Path Λ v} {r : Path Λ w} (he : DetV blk M e p q) (hf : DetV blk M f q r) : DetV blk M (.comp e f) p r :=
  detAt_comp blk he hf

/-- The identity expression has a determined value. -/
theorem detV_id (w : List (Fin n)) (p : Path Λ w) : DetV blk M (.id w) p p := detAt_id blk w p

/-- A closed expression determined with its value at an exterior label has its labelled evaluation there equal to its
value. -/
theorem lvalB_closed_of_detV {e : PExpr A inp out [] []} {x : Λ} (h : DetV blk M e (atLabel x) (atLabel x)) :
    lvalB blk e (atLabel x, ()) (atLabel x, ()) = PExpr.value dim M e () () := by
  rw [h]
  simp

/-- Determination along walks is kept by transports of the words. -/
theorem detV_castW {u u' v v' : List (Fin n)} (hu : u = u') (hv : v = v') (e : PExpr A inp out u v) (y y' : Λ)
    (ws ws' : List (LabVal D' nC'))
    (h : DetV blk M e (wiresPath tagS codeS y ws (w := u)) (wiresPath tagS codeS y' ws' (w := v))) :
    DetV blk M (castP hu hv e) (wiresPath tagS codeS y ws (w := u')) (wiresPath tagS codeS y' ws' (w := v')) := by
  subst hu; subst hv; exact h

/-- **Tensor products along walks**: the output walks concatenate; when the second output path does not start where
the first ends, a value vanishes. -/
theorem detV_tensorW {u v u' v' : List (Fin n)} {f : PExpr A inp out u v} {g : PExpr A inp out u' v'} (y y' z : Λ)
    (ws vs₁ vs₂ : List (LabVal D' nC')) (h1 : vs₁.length = v.length)
    (hf : DetV blk M f (wiresPath tagS codeS y ws (w := u)) (wiresPath tagS codeS y' vs₁ (w := v)))
    (hg : DetV blk M g (wiresPath tagS codeS (wiresLabel tagS codeS y (ws.take u.length)) (ws.drop u.length)
      (w := u')) (wiresPath tagS codeS z vs₂ (w := v'))) :
    DetV blk M (.tensor f g) (wiresPath tagS codeS y ws (w := u ++ u'))
      (wiresPath tagS codeS y' (vs₁ ++ vs₂) (w := v ++ v')) := by
  have h := detAt_tensor' blk (p := wiresPath tagS codeS y ws (w := u ++ u')) hf
    (by rw [pathR_wiresPath]; exact hg)
  by_cases hz : z = wiresLabel tagS codeS y' vs₁
  · subst hz
    rw [join_wiresPath tagS codeS y' vs₁ vs₂ v v' h1] at h
    exact h
  · have hk : (PExpr.value dim M f ⊗ₖ PExpr.value dim M g).submatrix (appendEquiv dim v v')
        (appendEquiv dim u u') = 0 := by
      by_cases ha : wiresLabel tagS codeS y' vs₁ = wiresLabel tagS codeS y (ws.take u.length)
      · have hg0 : PExpr.value dim M g = 0 := detAt_eq_zero_of_ends blk hg fun ⟨h0, _⟩ => hz (h0.trans ha.symm)
        rw [hg0]
        ext j i
        simp
      · have hf0 : PExpr.value dim M f = 0 := by
          refine detAt_eq_zero_of_ends blk hf fun ⟨_, hl⟩ => ha ?_
          have hl' : wiresLabel tagS codeS y' (vs₁.take v.length) = wiresLabel tagS codeS y (ws.take u.length) := hl
          rwa [List.take_of_length_le (l := vs₁) h1.le] at hl'
        rw [hf0]
        ext j i
        simp
    rw [hk] at h
    show DetAt blk _ _ _ ((PExpr.value dim M f ⊗ₖ PExpr.value dim M g).submatrix _ _)
    rw [hk]
    exact detAt_zero_retarget blk h _

/-- **Reflections of closed-left expressions** determined at every exterior label are determined with their value,
from the label path of an exterior to that exterior, when the exchanged atoms have the conjugate transposed blocks and
local matrices. -/
theorem detV_flip (σ : K →+* K) (sw : A → A) (hi : ∀ a, inp (sw a) = out a) (ho : ∀ a, out (sw a) = inp a)
    (hsw : ∀ a, lvalB blk (castP (hi a) (ho a) (.atom (sw a))) = (lvalB blk (.atom a))ᵀ.map σ)
    (hswM : ∀ a, PExpr.value dim M (castP (hi a) (ho a) (.atom (sw a))) = (M a)ᵀ.map σ)
    {w : List (Fin n)} (Z : PExpr A inp out [] w) (πZ : Λ → Path Λ w)
    (Mz : Λ → ∀ a, Matrix (WordIdx dim (out a)) (WordIdx dim (inp a)) K)
    (hZ : ∀ y, DetAt blk Z (atLabel y) (πZ y) (PExpr.value dim (Mz y) Z)) (h0 : ∀ y, πZ y 0 = y) (y₀ : Λ)
    (hM : Mz y₀ = M) : DetV blk M (PExpr.flipG sw hi ho Z) (πZ y₀) (atLabel y₀) := by
  have h := detAt_flipG_closed blk σ sw hi ho hsw Z πZ (fun y => PExpr.value dim (Mz y) Z) hZ h0 y₀
  rw [hM, ← value_flipG σ sw hi ho M hswM Z] at h
  exact h

/-- The label after a walk, as a permutation of the labels. -/
def wiresEquiv (ws : List (LabVal D' nC')) : Λ ≃ Λ where
  toFun m := wiresLabel tagS codeS m ws
  invFun m := wiresLabel tagS codeS m (ws.reverse.map revVal)
  left_inv m := wiresLabel_reverse tagS codeS m ws
  right_inv m := by
    have h := wiresLabel_reverse tagS codeS m (ws.reverse.map revVal)
    have hrr : ∀ v : LabVal D' nC', revVal (revVal v) = v := fun ⟨a, b, c, o⟩ => by simp [revVal]
    have hrev : (ws.reverse.map revVal).reverse.map revVal = ws := by
      simp only [List.map_reverse, List.reverse_reverse, List.map_map, Function.comp_def, hrr, List.map_id']
    rwa [hrev] at h

/-- The wire equivalence follows the wires from a label. -/
theorem wiresEquiv_apply (ws : List (LabVal D' nC')) (m : Λ) :
    wiresEquiv tagS codeS ws m = wiresLabel tagS codeS m ws := rfl

/-- The path at a label on the empty word is the wire path. -/
theorem atLabel_eq_wiresPath (y : Λ) (ws : List (LabVal D' nC')) :
    (atLabel y : Path Λ ([] : List (Fin n))) = wiresPath tagS codeS y ws := by
  funext i; obtain ⟨i, hi⟩ := i
  have : i = 0 := by simp at hi; omega
  subst this; rfl

end Wires

/-! ## The local matrices of the cups and caps of a rotation -/

section RotLocal

variable {n : ℕ} {Λ : Type} [Fintype Λ] [DecidableEq Λ] {dim : Fin n → ℕ} {K : Type} [CommRing K]
  {A : Type} {inp out : A → List (Fin n)}
  (blk : ∀ a, Path Λ (inp a) → Path Λ (out a) → Matrix (WordIdx dim (out a)) (WordIdx dim (inp a)) K)
  {X : Type} (lt dl : X → Fin n) (cupA capA : List X → X → A) (hci : ∀ l x, inp (cupA l x) = [])
  (hco : ∀ l x, out (cupA l x) = [dl x, lt x]) (hpi : ∀ l x, inp (capA l x) = [dl x, lt x])
  (hpo : ∀ l x, out (capA l x) = [])
  {G : Type} [_root_.Group G] [MulAction G Λ] {D' nC' : ℕ} [NeZero D'] (tagS : Fin D' → G) (codeS : Fin nC' → G)

/-- **The cups and caps of a rotation have their blocks at the labels of a walk as local matrices**: at every global
label `x`, the cup and the cap of the letter `i` have the blocks at the outer label after `i + 1` and the middle label
after `i` letters of the walk from `e x`. -/
def RotLocal (Lx : List X) (vs : List (LabVal D' nC')) (e : Λ ≃ Λ)
    (mat : Λ → ∀ a, Matrix (WordIdx dim (out a)) (WordIdx dim (inp a)) K) : Prop :=
  (∀ x i (hi : i < Lx.length),
      PExpr.value dim (mat x) (castP (hci (Lx.drop (i + 1)) Lx[i]) (hco (Lx.drop (i + 1)) Lx[i])
        (.atom (cupA (Lx.drop (i + 1)) Lx[i]))) = fun j k =>
        lvalB blk (castP (hci (Lx.drop (i + 1)) Lx[i]) (hco (Lx.drop (i + 1)) Lx[i])
          (.atom (cupA (Lx.drop (i + 1)) Lx[i])))
          (cupPath (dl Lx[i]) (lt Lx[i]) (wiresLabel tagS codeS (e x) (vs.take (i + 1)))
            (wiresLabel tagS codeS (e x) (vs.take i)), j) (atLabel (wiresLabel tagS codeS (e x) (vs.take (i + 1))), k))
    ∧ (∀ x i (hi : i < Lx.length),
      PExpr.value dim (mat x) (castP (hpi (Lx.drop (i + 1)) Lx[i]) (hpo (Lx.drop (i + 1)) Lx[i])
        (.atom (capA (Lx.drop (i + 1)) Lx[i]))) = fun j k =>
        lvalB blk (castP (hpi (Lx.drop (i + 1)) Lx[i]) (hpo (Lx.drop (i + 1)) Lx[i])
          (.atom (capA (Lx.drop (i + 1)) Lx[i])))
          (atLabel (wiresLabel tagS codeS (e x) (vs.take (i + 1))), j)
          (cupPath (dl Lx[i]) (lt Lx[i]) (wiresLabel tagS codeS (e x) (vs.take (i + 1)))
            (wiresLabel tagS codeS (e x) (vs.take i)), k))

end RotLocal

/-! ## The labelled four-copy expression -/

namespace Ribbon

section FourCopy

variable {N : ℕ} {W : Type} {L : PlanarCounting.Statement.ExactFieldPresentation} {T : TypedRecordTables L}
  (ρ : CompiledRoles T N W) [NeZero T.letters] {Λ : Type} [Fintype Λ] [DecidableEq Λ] {dim : Fin T.letters → ℕ}
  {K : Type} [CommRing K] (σ : K →+* K)
  (blkQ : ∀ o : QCode (withReaders T.signature).coupons T.letters (1 + 2 * N), Path Λ (qInpQ ρ o) →
    Path Λ (qOutQ ρ o) → Matrix (WordIdx dim (qOutQ ρ o)) (WordIdx dim (qInpQ ρ o)) K)
  {G : Type} [_root_.Group G] [MulAction G Λ] {D' nC' : ℕ} [NeZero D'] (tagS : Fin D' → G) (codeS : Fin nC' → G)

/-- The cups and caps of the rotation of an expression of codes have their blocks at the labels of a walk as local
matrices. -/
abbrev QRotLocal (ctx : List (LabRef (1 + 2 * N))) (Lx : List (CompiledLetter N × LabRef (1 + 2 * N)))
    (vs : List (LabVal D' nC')) (e : Λ ≃ Λ)
    (mat : Λ → ∀ o : QCode (withReaders T.signature).coupons T.letters (1 + 2 * N),
      Matrix (WordIdx dim (qOutQ ρ o)) (WordIdx dim (qInpQ ρ o)) K) : Prop :=
  RotLocal blkQ (fun x => ρ.letter x.1) (fun x => ρ.letter (CompiledLetter.dualL x.1)) (qCupCode ρ false ctx)
    (qCupCode ρ true ctx) (qInpQ_cup ρ ctx) (qOutQ_cup ρ ctx) (qInpQ_cap ρ ctx) (qOutQ_cap ρ ctx) tagS codeS Lx vs e
    mat

/-- **The labelled four-copy expression is determined at every exterior label with its value at the local matrices
of the label** (Lemma 17.26). -/
theorem detV_qCmpExpr (Lx Ux : List (CompiledLetter N × LabRef (1 + 2 * N))) (r : List (CompiledLetter N))
    (P : RefExprL (withReaders T.signature) (1 + 2 * N) []
      ((Lx.map Prod.fst ++ Ux.map Prod.fst ++ r).map ρ.letter))
    (mat : Λ → ∀ o : QCode (withReaders T.signature).coupons T.letters (1 + 2 * N),
      Matrix (WordIdx dim (qOutQ ρ o)) (WordIdx dim (qInpQ ρ o)) K)
    (vsA vsB : List (LabVal D' nC')) (hA : vsA.length = Lx.length + Ux.length + r.length)
    (hB : vsB.length = Lx.length + Ux.length + r.length) (e₁ e₂ : Λ ≃ Λ)
    (hsw : ∀ o, lvalB blkQ (castP (qInpQ_swap ρ o) (qOutQ_swap ρ o) (.atom (qSwap o))) =
      (lvalB blkQ (.atom o))ᵀ.map σ)
    (hswM : ∀ x o, PExpr.value dim (mat x) (castP (qInpQ_swap ρ o) (qOutQ_swap ρ o) (.atom (qSwap o))) =
      (mat x o)ᵀ.map σ)
    (hE0 : ∀ x, DetV blkQ (mat x) (qCopyE ρ (qWhichAtom false) (qWhichAtom_fst false) P) (atLabel x)
      (wiresPath tagS codeS x vsA))
    (hE1 : ∀ x, DetV blkQ (mat x) (qCopyE ρ (fun a => qPrependAtom ((Lx.map Prod.snd).map (whichLabRef false) ++
        bentLabs ((Lx.map Prod.snd).map (whichLabRef true))) (qWhichAtom true a)) (qPrependWhich_fst _ true) P)
      (atLabel (e₁ x)) (wiresPath tagS codeS (e₁ x) vsB))
    (hE2 : ∀ x, DetV blkQ (mat x) (qCopyE ρ (fun a => qPrependAtom ((Lx.map Prod.snd).map (whichLabRef false) ++
        (Ux.map Prod.snd).map (whichLabRef true) ++ bentLabs ((Lx.map Prod.snd ++ Ux.map Prod.snd).map
          (whichLabRef true))) (qWhichAtom true a)) (qPrependWhich_fst _ true) P)
      (atLabel (e₂ x)) (wiresPath tagS codeS (e₂ x) vsB))
    (hR1 : QRotLocal ρ blkQ tagS codeS ((Lx.map Prod.snd).map (whichLabRef false)) (qWhichX true Lx) vsB e₁ mat)
    (hR2 : QRotLocal ρ blkQ tagS codeS ((Lx.map Prod.snd).map (whichLabRef false) ++
      (Ux.map Prod.snd).map (whichLabRef true)) (qWhichX true (Lx ++ Ux)) vsB e₂ mat)
    (hL1 : ∀ x, wiresLabel tagS codeS (e₁ x) (vsB.take Lx.length) = wiresLabel tagS codeS x (vsA.take Lx.length))
    (hL2 : ∀ x, wiresLabel tagS codeS (e₂ x) (vsB.take (Lx.length + Ux.length)) =
      wiresLabel tagS codeS x (vsA.take (Lx.length + Ux.length)))
    (hU : (vsA.drop Lx.length).take Ux.length = (vsB.drop Lx.length).take Ux.length) (x : Λ) :
    DetV blkQ (mat x) (qCmpExpr ρ Lx Ux r P) (atLabel x) (atLabel x) := by
  classical
  set k := Lx.length with hk
  set ku := Ux.length with hku
  set kr := r.length with hkr
  set rotB := vsB.drop k ++ vsB.take k with hrotB
  set W1 := vsA.take k ++ (rotB ++ vsA.drop k) with hW1
  unfold qCmpExpr
  dsimp only
  refine detV_comp blkQ (mat x) (q := wiresPath tagS codeS x vsA) ?_ ?_
  swap
  · exact detV_flip blkQ (mat x) σ qSwap (qInpQ_swap ρ) (qOutQ_swap ρ) hsw (hswM x) _
      (fun y => wiresPath tagS codeS y vsA) mat hE0 (fun _ => rfl) x rfl
  refine detV_comp blkQ (mat x) (q := wiresPath tagS codeS x W1) ?_ ?_
  · refine detV_comp blkQ (mat x) (q := wiresPath tagS codeS x vsA) (hE0 x) ?_
    refine detV_castW blkQ (mat x) tagS codeS _ rfl _ x x vsA W1 ?_
    refine detV_tensorW blkQ (mat x) tagS codeS x x (wiresLabel tagS codeS x (vsA.take k)) vsA (vsA.take k)
      (rotB ++ vsA.drop k) (by simp [hA]; omega) ?_ ?_
    · have h1 : (wiresPath tagS codeS x vsA : Path Λ ((Lx.map Prod.fst).map ρ.letter)) =
          wiresPath tagS codeS x (vsA.take k) := by
        rw [wiresPath_take]; simp [hk]
      rw [h1]
      exact detV_id blkQ (mat x) _ _
    · have hl : ((Lx.map Prod.fst).map ρ.letter).length = k := by simp [hk]
      rw [hl]
      refine detV_tensorW blkQ (mat x) tagS codeS (wiresLabel tagS codeS x (vsA.take k))
        (wiresLabel tagS codeS x (vsA.take k)) (wiresLabel tagS codeS x (vsA.take k)) (vsA.drop k) rotB
        (vsA.drop k) (by simp [rotB, hB]; omega) ?_ ?_
      · rw [← atLabel_eq_wiresPath]
        have hrot := detAt_rotWordG blkQ (fun x => ρ.letter x.1) (fun x => ρ.letter (CompiledLetter.dualL x.1))
          (qCupCode ρ false ((Lx.map Prod.snd).map (whichLabRef false)))
          (qCupCode ρ true ((Lx.map Prod.snd).map (whichLabRef false)))
          (qInpQ_cup ρ _) (qOutQ_cup ρ _) (qInpQ_cap ρ _) (qOutQ_cap ρ _) tagS codeS (qWhichX true Lx)
          (r := (Ux.map Prod.fst).map ρ.letter ++ r.map ρ.letter) (castP rfl (by rw [map_qWhichX]; simp) _) vsB
          (by simp [qWhichX, hB]; omega) e₁ mat
          (fun x' => detAt_castP_wires blkQ tagS codeS _ _ _ _ vsB (mat x') (hE1 x')) hR1.1 hR1.2 x
        have hL' : (qWhichX true Lx).length = k := by simp [qWhichX, hk]
        rw [hL', hL1] at hrot
        exact detAt_castP_wires blkQ tagS codeS _ _ _ _ rotB (mat x) hrot
      · simp only [List.length_nil, List.take_zero, List.drop_zero, wiresLabel_nil]
        exact detV_id blkQ (mat x) _ _
  · -- the walks of the second half
    have hkA : (vsA.take k).length = k := by simp [hA]; omega
    have hkuB : ku ≤ (vsB.drop k).length := by simp [hB]; omega
    have hT1 : W1.take (k + ku) = vsA.take (k + ku) := by
      rw [hW1, List.take_append, List.take_of_length_le (by omega), hkA, Nat.add_sub_cancel_left, hrotB,
        List.append_assoc, List.take_append_of_le_length hkuB, ← hU, ← List.take_add]
    have hD1 : W1.drop (k + ku) = vsB.drop (k + ku) ++ (vsB.take k ++ vsA.drop k) := by
      rw [hW1]
      conv_lhs => rw [show k + ku = (vsA.take k).length + ku by omega]
      rw [List.drop_length_add_append, hrotB, List.append_assoc, List.drop_append_of_le_length hkuB, List.drop_drop]
    have hT2 : (W1.drop (k + ku)).take (kr + (k + ku)) = vsB.drop (k + ku) ++ vsB.take (k + ku) := by
      rw [hD1]
      conv_lhs => rw [show kr + (k + ku) = (vsB.drop (k + ku)).length + ((vsB.take k).length + ku) by
        simp [hB]; omega]
      rw [List.take_length_add_append, List.take_length_add_append, hU, ← List.take_add]
    have hD2 : (W1.drop (k + ku)).drop (kr + (k + ku)) = vsA.drop (k + ku) := by
      rw [hD1]
      conv_lhs => rw [show kr + (k + ku) = (vsB.drop (k + ku)).length + ((vsB.take k).length + ku) by
        simp [hB]; omega]
      rw [List.drop_length_add_append, List.drop_length_add_append, List.drop_drop]
    have hy2 : wiresLabel tagS codeS x (W1.take (k + ku)) = wiresLabel tagS codeS x (vsA.take (k + ku)) := by
      rw [hT1]
    have hP2 : ∀ {w : List (Fin T.letters)}, (wiresPath tagS codeS x vsA : Path Λ w) =
        wiresPath tagS codeS x (W1.take (k + ku) ++ ([] ++ vsA.drop (k + ku))) := by
      intro w
      rw [hT1, List.nil_append, List.take_append_drop]
    refine detV_castW blkQ (mat x) tagS codeS _ _ _ x x W1 vsA ?_
    rw [hP2]
    refine detV_tensorW blkQ (mat x) tagS codeS x x (wiresLabel tagS codeS x (W1.take (k + ku))) W1
      (W1.take (k + ku)) ([] ++ vsA.drop (k + ku)) (by simp [hW1, hrotB, hA, hB]; omega) ?_ ?_
    · have h1 : (wiresPath tagS codeS x W1 : Path Λ ((Lx.map Prod.fst ++ Ux.map Prod.fst).map ρ.letter)) =
          wiresPath tagS codeS x (W1.take (k + ku)) := by
        rw [wiresPath_take]; simp [hk, hku]
      rw [h1]
      exact detV_id blkQ (mat x) _ _
    · have hl : ((Lx.map Prod.fst ++ Ux.map Prod.fst).map ρ.letter).length = k + ku := by simp [hk, hku]
      rw [hl]
      have hl2 : (r.map ρ.letter ++ (Lx.map Prod.fst ++ Ux.map Prod.fst).map ρ.letter).length = kr + (k + ku) := by
        simp [hk, hku, hkr]
      refine detV_tensorW blkQ (mat x) tagS codeS (wiresLabel tagS codeS x (W1.take (k + ku)))
        (wiresLabel tagS codeS x (W1.take (k + ku)))
        (wiresLabel tagS codeS (wiresLabel tagS codeS x (W1.take (k + ku))) ((W1.drop (k + ku)).take (kr + (k + ku))))
        (W1.drop (k + ku)) [] (vsA.drop (k + ku)) rfl ?_ ?_
      · rw [← atLabel_eq_wiresPath]
        set rot2 := vsB.drop (k + ku) ++ vsB.take (k + ku) with hrot2
        have hin : (wiresPath tagS codeS (wiresLabel tagS codeS x (W1.take (k + ku))) (W1.drop (k + ku)) :
            Path Λ (r.map ρ.letter ++ (Lx.map Prod.fst ++ Ux.map Prod.fst).map ρ.letter)) =
            wiresPath tagS codeS (wiresLabel tagS codeS x (W1.take (k + ku))) rot2 := by
          rw [wiresPath_take, hl2, hT2]
        rw [hin]
        set F : Λ ≃ Λ := e₂.trans (wiresEquiv tagS codeS (vsB.take (k + ku))) with hF
        have hFx : F x = wiresLabel tagS codeS x (W1.take (k + ku)) := by
          rw [hy2, ← hL2 x]; rfl
        have hZ := fun x' => detAt_rotWordG blkQ (fun x => ρ.letter x.1)
          (fun x => ρ.letter (CompiledLetter.dualL x.1))
          (qCupCode ρ false ((Lx.map Prod.snd).map (whichLabRef false) ++ (Ux.map Prod.snd).map (whichLabRef true)))
          (qCupCode ρ true ((Lx.map Prod.snd).map (whichLabRef false) ++ (Ux.map Prod.snd).map (whichLabRef true)))
          (qInpQ_cup ρ _) (qOutQ_cup ρ _) (qInpQ_cap ρ _) (qOutQ_cap ρ _) tagS codeS (qWhichX true (Lx ++ Ux))
          (r := r.map ρ.letter) (castP rfl (by rw [map_qWhichX]; simp) _) vsB
          (by simp [qWhichX, hB]; omega) e₂ mat
          (fun x' => detAt_castP_wires blkQ tagS codeS _ _ _ _ vsB (mat x') (hE2 x')) hR2.1 hR2.2 x'
        have hL' : (qWhichX true (Lx ++ Ux)).length = k + ku := by simp [qWhichX, hk, hku]
        simp only [hL'] at hZ
        refine detV_flip blkQ (mat x) σ qSwap (qInpQ_swap ρ) (qOutQ_swap ρ) hsw (hswM x) _
          (fun y => wiresPath tagS codeS y rot2) (fun y => mat (F.symm y)) (fun y => ?_) (fun _ => rfl) _ ?_
        · have hy : wiresLabel tagS codeS (e₂ (F.symm y)) (vsB.take (k + ku)) = y := F.apply_symm_apply y
          have h := hZ (F.symm y)
          rw [hy] at h
          exact detAt_castP_wires blkQ tagS codeS _ _ _ _ rot2 (mat (F.symm y)) h
        · rw [← hFx, Equiv.symm_apply_apply]
      · rw [hl2, hD2]
        exact detV_id blkQ (mat x) _ _

end FourCopy

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
