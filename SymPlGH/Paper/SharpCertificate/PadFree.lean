module

public import SymPlGH.Paper.SharpCertificate.PadWeights

/-!
# Seed data without the closing pads

Seed data whose strings are the stored row strings and the duals of the padded carries, with their vectors, give seed
data with the same grades, decoders and gauges whose strings are the strings without their closing pads: the row
string of degree `j` without its last pad (`2j` letters) and the column string without its first pad (two letters).
Every state of the seed is capped at each occurrence of a closing pad (`Realized.drop`): at a pad of a string summed
against its vector the weight of the cap is a multiple of the vector of the pad, which the vector of the string
splits off; at a pad of a string left free the weight pairs with the vector of the pad to a nonzero constant. So every
identity of the seed holds for the new data, with a new nonzero constant.

* `freeStr`, `freeVec`, `freeWord`: the strings, vectors and words of the new data.
* `JnLaw`, `VxLaw`, `EdgeLaw`: the identities of the states.
* `entranceSeedData_padFree`: the new seed data.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Even.Exist

open SymPlGH.Record.Direct SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.NativeOwner
open scoped BigOperators Matrix

section Lists

theorem dualWord_snoc (U : Word) (x : Letter) :
    WordNode.dualWord (U ++ [x]) = (x.1, !x.2) :: WordNode.dualWord U := by
  simp [WordNode.dualWord]

theorem pathChain_of_snoc (lp : ℕ → ℕ × ℕ) {U : Word} {x : Letter} (h : PathChain lp 1 (U ++ [x]))
    (hx : (letterPathOf lp x).1 = 1) : PathChain lp 1 U := by
  rw [pathChain_iff_pathSpan] at h ⊢
  obtain ⟨m, h1, h2⟩ := (pathSpan_append lp 1 U [x] 1).mp h
  have hm : m = 1 := by
    simp only [PathSpan] at h2
    rw [← h2.1, hx]
  rw [hm] at h1
  exact h1

theorem pathChain_append_one (lp : ℕ → ℕ × ℕ) {U W : Word} (hU : PathChain lp 1 U) (hW : PathChain lp 1 W) :
    PathChain lp 1 (U ++ W) := by
  rw [pathChain_iff_pathSpan] at hU hW ⊢
  exact (pathSpan_append lp 1 U W 1).mpr ⟨1, hU, hW⟩

theorem pathChain_nil (lp : ℕ → ℕ × ℕ) : PathChain lp 1 [] := rfl

theorem old_append {P : ℕ → Prop} {U W : Word} (hU : ∀ a ∈ U, P a.1) (hW : ∀ a ∈ W, P a.1) :
    ∀ a ∈ U ++ W, P a.1 := by
  intro a ha
  rcases List.mem_append.mp ha with h | h
  · exact hU a h
  · exact hW a h

theorem old_dualWord {P : ℕ → Prop} {U : Word} (hU : ∀ a ∈ U, P a.1) : ∀ a ∈ WordNode.dualWord U, P a.1 := by
  intro a ha
  simp only [WordNode.dualWord, List.mem_map, List.mem_reverse] at ha
  obtain ⟨b, hb, rfl⟩ := ha
  exact hU b hb

theorem sumOver_singleton {M : Type} [AddCommMonoid M] (dim : ℕ → ℕ) (x : Letter) (f : List ℕ → M) :
    sumOver dim [x] f = ∑ i : Fin (dim x.1), f [i.val] := rfl

/-- Pulling a finite sum of multiples out of a sum over assignments. -/
theorem sumOver_pull (dim : ℕ → ℕ) {n : ℕ} (W : Word) (F : Fin n → List ℕ → ℂ) (c : Fin n → ℂ) :
    sumOver dim W (fun z => ∑ p, c p * F p z) = ∑ p, c p * sumOver dim W (F p) := by
  rw [sumOver_finset_sum]
  exact Finset.sum_congr rfl fun p _ => sumOver_mul_left dim W (c p) (F p)

end Lists

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T}
  {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (divides : phasePeriod ∣ period) (twoPower : ∃ a : ℕ, phasePeriod = 2 ^ a)

variable (E : EvenTableLetters D DL DR C) {N : ℕ}

/-- The strings without their closing pads. -/
def freeStr (_E : EvenTableLetters D DL DR C) : Bool → ℕ → Word
  | false, j => rowFreeWord D DL DR C divides twoPower j
  | true, j => columnFreeWord D DL DR C divides twoPower j

/-- The vectors of the strings without their closing pads. -/
def freeVec : Bool → ℕ → ℕ → List ℕ → E.K.K
  | false => E.rowVecFree divides twoPower
  | true => E.columnVecFree divides twoPower

/-- The words of the states of the new seed data. -/
def freeWord (data : EntranceSeedData E N) : SeedCat D N → Word
  | .inl (s, j) => freeStr divides twoPower E s (j.val + 1) ++ (WordNode.dualWord (freeStr divides twoPower E s 1) ++
      WordNode.dualWord (freeStr divides twoPower E s (predGrade N (j.val + 1))))
  | .inr (.inl ⟨s, m⟩) => WordNode.dualWord (freeStr divides twoPower E s (m.1.2.val + 1)) ++ (data.dd s m).word
  | .inr (.inr ()) => freeStr divides twoPower E true 1 ++ freeStr divides twoPower E false 1

/-- The identity of a junction for the new strings. -/
def JnLaw (s : Bool) (j : Fin N) (St : List ℕ → E.K.K) : Prop :=
  ∃ κ : E.K.K, κ ≠ 0 ∧ ∀ x, x < q → ∀ w y'', Valid E.dim (freeStr divides twoPower E s 1) w →
    Valid E.dim (freeStr divides twoPower E s (predGrade N (j.val + 1))) y'' →
    sumOver E.dim (freeStr divides twoPower E s (j.val + 1)) (fun y => St (y ++ (w.reverse ++ y''.reverse)) *
      freeVec divides twoPower E s (j.val + 1) x y) =
      κ * (freeVec divides twoPower E s 1 x w * freeVec divides twoPower E s (predGrade N (j.val + 1)) x y'')

/-- The identity of a vertex state for the new strings. -/
def VxLaw (data : EntranceSeedData E N) (s : Bool) (m : NormalState D N s) (St : List ℕ → E.K.K) : Prop :=
  ∃ κ : E.K.K, κ ≠ 0 ∧ ∀ a, a < q → ∀ t, Valid E.dim (freeStr divides twoPower E s (m.1.2.val + 1)) t →
    sumOver E.dim (WordNode.dualWord (data.dd s m).word) (fun z =>
      St (t.reverse ++ z.reverse) * (data.dd s m).entry (z ++ [a])) =
      κ * (E.ι (((framedFieldsOf D s).getD m.1.1.val fun _ => 0) a) * data.gauge s a ^ (m.1.2.val + 1) *
        freeVec divides twoPower E s (m.1.2.val + 1) a t)

/-- The identity of the edge coupon for the new strings. -/
def EdgeLaw (data : EntranceSeedData E N) (St : List ℕ → E.K.K) : Prop :=
  ∃ κ : E.K.K, κ ≠ 0 ∧ ∀ x y, x < q → y < q →
    data.gauge false x * data.gauge true y * sumOver E.dim (freeStr divides twoPower E true 1) (fun w =>
      sumOver E.dim (freeStr divides twoPower E false 1) (fun w' =>
        freeVec divides twoPower E true 1 y w * St (w ++ w') * freeVec divides twoPower E false 1 x w')) =
      κ * E.ι (framedBlock D x y ^ 2)

/-! ### Paths and letters of the pieces -/

theorem path_rowPad : letterPathOf E.letterPath (rowPadLetter D DL DR C divides twoPower) = (1, 1) := by
  rw [E.letterPath_index]
  rfl

theorem path_rowPad_flag :
    letterPathOf E.letterPath ((rowPadLetter D DL DR C divides twoPower).1, true) = (1, 1) := by
  rw [show ((rowPadLetter D DL DR C divides twoPower).1, true) =
    (tableLetterIndex D DL DR (rowPadEnd D DL DR C divides twoPower), true) from rfl, E.letterPath_index]
  rfl

theorem path_columnPad : letterPathOf E.letterPath (columnPadLetter D DL DR C) = (1, 1) := by
  rw [E.letterPath_index]
  rfl

theorem path_columnPad_plain :
    letterPathOf E.letterPath ((columnPadLetter D DL DR C).1, false) = (1, 1) := by
  rw [show ((columnPadLetter D DL DR C).1, false) =
    (tableLetterIndex D DL DR (closingKeyL D DL DR C), false) from rfl, E.letterPath_index]
  rfl

variable {E}

theorem rowFree_old (j : ℕ) : ∀ a ∈ rowFreeWord D DL DR C divides twoPower j, a.1 ∈ E.oldLetters := by
  intro a ha
  apply E.rowStringWord_old divides twoPower j
  rw [rowStringWord_eq_free]
  exact List.mem_append_left _ ha

theorem columnFree_old (j : ℕ) : ∀ a ∈ columnFreeWord D DL DR C divides twoPower j, a.1 ∈ E.oldLetters := by
  intro a ha
  apply old_dualWord (E.paddedWord_old (stringLabel C divides twoPower j))
  rw [columnWord_eq_free]
  exact List.mem_cons_of_mem _ ha

variable (data : EntranceSeedData E N)

theorem rowFree_based (hs : ∀ j, data.str false j = rowStringWord D DL DR C divides twoPower j) (j : ℕ) (h1 : 1 ≤ j)
    (hN : j ≤ N) : PathChain E.letterPath 1 (rowFreeWord D DL DR C divides twoPower j) := by
  have h := data.strBased false j h1 hN
  rw [hs, rowStringWord_eq_free] at h
  exact pathChain_of_snoc E.letterPath h (by rw [path_rowPad divides twoPower E])

theorem columnFree_based (hc : ∀ j, data.str true j =
    WordNode.dualWord (paddedWord D DL DR C (stringLabel C divides twoPower j))) (j : ℕ) (h1 : 1 ≤ j)
    (hN : j ≤ N) : PathChain E.letterPath 1 (columnFreeWord D DL DR C divides twoPower j) := by
  have h := data.strBased true j h1 hN
  rw [hc, columnWord_eq_free] at h
  obtain ⟨-, e⟩ := h
  rw [path_columnPad E] at e
  exact e

theorem dd_old (s : Bool) (m : NormalState D N s) : ∀ a ∈ (data.dd s m).word, a.1 ∈ E.oldLetters := by
  intro a ha
  apply data.old (.inr (.inl ⟨s, m⟩))
  rw [data.vxWord]
  exact List.mem_append_right _ ha

theorem dd_based (s : Bool) (m : NormalState D N s) : PathChain E.letterPath 1 (data.dd s m).word := by
  have h := pathChain_dualWord E.letterPath _ (data.zBased s m)
  rwa [dualWord_dualWord] at h

theorem realized_old (c : SeedCat D N) :
    EvenTableLetters.Realized E (data.word c) ((data.packet c).stateEntry (data.state c)) :=
  ⟨data.packet c, data.vector c, data.state c, rfl⟩

local notation "scD" => emptyDualScale D.residuePalette D.presentation.field.complexEmbedding () ()
local notation "gRD" => ((DR.labelGauge⁻¹ : ℂˣ) : ℂ)

omit [Nonempty (Fin q)] in
theorem valid_cons {dim : ℕ → ℕ} {x : Letter} {W : Word} {p : ℕ} {l : List ℕ} (hp : p < dim x.1)
    (hl : Valid dim W l) : Valid dim (x :: W) (p :: l) := List.Forall₂.cons hp hl

omit [Nonempty (Fin q)] in
theorem valid_app {dim : ℕ → ℕ} {U W : Word} {u w : List ℕ} (hu : Valid dim U u) (hw : Valid dim W w) :
    Valid dim (U ++ W) (u ++ w) := List.rel_append hu hw

/-- `Realized.drop` with the weight of the costate named. -/
theorem realized_dropW {U W : Word} {x : Letter} (oldU : ∀ a ∈ U, a.1 ∈ E.oldLetters)
    (basedU : PathChain E.letterPath 1 U) (oldW : ∀ a ∈ W, a.1 ∈ E.oldLetters) (basedW : PathChain E.letterPath 1 W)
    (Px : E.WordPacket [x]) {f : Matrix Unit Px.Index ℂ}
    (K : Px.packet.cut.PaidMap (NativePacketCut.empty D.residuePalette D.presentation.field.complexEmbedding) f)
    (wt : Fin (E.dim x.1) → ℂ) (hwt : ∀ p, ∑ b, f () b * star (Px.coord (p, ()) b) = wt p)
    {St : List ℕ → E.K.K} (hr : EvenTableLetters.Realized E (U ++ x :: W) St) :
    ∃ St' : List ℕ → E.K.K, EvenTableLetters.Realized E (U ++ W) St' ∧ ∃ lam : ℂ, lam ≠ 0 ∧ ∀ u w,
      Valid E.dim U u → Valid E.dim W w → E.K.complexEmbedding (St' (u ++ w)) =
        lam * ∑ p : Fin (E.dim x.1), wt p * E.K.complexEmbedding (St (u ++ p.val :: w)) := by
  obtain ⟨St', h, lam, hl, r⟩ := EvenTableLetters.Realized.drop oldU basedU oldW basedW Px K hr
  exact ⟨St', h, lam, hl, fun u w hu hw => by rw [r u w hu hw]; simp only [hwt]⟩

/-! ### The vertex states -/

theorem vx_rows (hs : ∀ j, data.str false j = rowStringWord D DL DR C divides twoPower j)
    (hvf : data.vec false = E.rowStringVec divides twoPower) (m : NormalState D N false) :
    ∃ St, EvenTableLetters.Realized E (freeWord divides twoPower E data (.inr (.inl ⟨false, m⟩))) St ∧
      VxLaw divides twoPower E data false m St := by
  have hg1 : 1 ≤ m.1.2.val + 1 := Nat.le_add_left 1 _
  have hgN : m.1.2.val + 1 ≤ N := m.1.2.isLt
  have hw : data.word (.inr (.inl ⟨false, m⟩)) = [] ++ ((rowPadLetter D DL DR C divides twoPower).1, true) ::
      (WordNode.dualWord (rowFreeWord D DL DR C divides twoPower (m.1.2.val + 1)) ++ (data.dd false m).word) := by
    rw [data.vxWord, hs, rowStringWord_eq_free, dualWord_snoc]
    rfl
  have oldW : ∀ a ∈ WordNode.dualWord (rowFreeWord D DL DR C divides twoPower (m.1.2.val + 1)) ++
      (data.dd false m).word, a.1 ∈ E.oldLetters :=
    old_append (old_dualWord (rowFree_old divides twoPower _)) (dd_old data false m)
  have basedW : PathChain E.letterPath 1 (WordNode.dualWord (rowFreeWord D DL DR C divides twoPower (m.1.2.val + 1)) ++
      (data.dd false m).word) :=
    pathChain_append_one _ (pathChain_dualWord _ _ (rowFree_based divides twoPower data hs _ hg1 hgN))
      (dd_based data false m)
  obtain ⟨St, hR, lam, hlam, rel⟩ := realized_dropW (by simp) (pathChain_nil _) oldW basedW
    (E.padChainRd divides twoPower) (E.padCapRd divides twoPower) (fun p => scD * star (E.rowPadRead divides twoPower
        p.val))
      (E.weight_capRd divides twoPower) ((realized_old data _).cast hw)
  refine ⟨St, hR, ?_⟩
  obtain ⟨κ, hκ, old⟩ := data.vxValue false m
  have hμ : lam * E.K.complexEmbedding κ * (scD * gRD) ≠ 0 :=
    mul_ne_zero (mul_ne_zero hlam ((map_ne_zero _).mpr hκ))
      (mul_ne_zero (emptyDualScale_ne_zero _ _) (Units.ne_zero _))
  refine (exists_field_const E.K.complexEmbedding
    (fun at' : ℕ × List ℕ => at'.1 < q ∧
      Valid E.dim (freeStr divides twoPower E false (m.1.2.val + 1)) at'.2)
    (fun at' => sumOver E.dim (WordNode.dualWord (data.dd false m).word) (fun z =>
      St (at'.2.reverse ++ z.reverse) * (data.dd false m).entry (z ++ [at'.1])))
    (fun at' => (E.ι (((framedFieldsOf D false).getD m.1.1.val fun _ => 0) at'.1) * data.gauge false at'.1 ^
        (m.1.2.val + 1)) * freeVec divides twoPower E false (m.1.2.val + 1) at'.1 at'.2)
    _ hμ ?key).elim fun κ' hκH => ?fin
  case fin =>
    obtain ⟨hκ', H⟩ := hκH
    refine ⟨κ', hκ', fun a ha t ht => ?_⟩
    have h := H (a, t) ⟨ha, ht⟩
    simp only at h
    exact h
  case key =>
    rintro ⟨a, t⟩ ⟨ha, ht⟩
    simp only
    change Valid E.dim (rowFreeWord D DL DR C divides twoPower (m.1.2.val + 1)) t at ht
    have term : ∀ p : Fin (E.dim (rowPadLetter D DL DR C divides twoPower).1),
        sumOver E.dim (WordNode.dualWord (data.dd false m).word) (fun z =>
          E.K.complexEmbedding ((data.packet (.inr (.inl ⟨false, m⟩))).stateEntry (data.state _)
            (p.val :: (t.reverse ++ z.reverse))) * E.K.complexEmbedding ((data.dd false m).entry (z ++ [a]))) =
        E.K.complexEmbedding κ * (E.K.complexEmbedding ((E.ι (((framedFieldsOf D false).getD m.1.1.val fun _ => 0) a)
            * data.gauge false a ^ (m.1.2.val + 1))) *
          (E.K.complexEmbedding (E.rowVecFree divides twoPower (m.1.2.val + 1) a t) *
            (gRD * E.rowPadRead divides twoPower p.val))) := by
      intro p
      have hv : Valid E.dim (data.str false (m.1.2.val + 1)) (t ++ [p.val]) := by
        rw [hs, rowStringWord_eq_free]
        exact valid_app ht (valid_cons p.isLt List.Forall₂.nil)
      have hv' : Valid E.dim (rowStringWord D DL DR C divides twoPower (m.1.2.val + 1)) (t ++ [p.val]) := by
        rw [← hs]; exact hv
      have o := old a ha (t ++ [p.val]) hv
      rw [hvf] at o
      calc sumOver E.dim (WordNode.dualWord (data.dd false m).word) (fun z =>
            E.K.complexEmbedding ((data.packet (.inr (.inl ⟨false, m⟩))).stateEntry (data.state _)
              (p.val :: (t.reverse ++ z.reverse))) * E.K.complexEmbedding ((data.dd false m).entry (z ++ [a])))
          = E.K.complexEmbedding (sumOver E.dim (WordNode.dualWord (data.dd false m).word) (fun z =>
              (data.packet (.inr (.inl ⟨false, m⟩))).stateEntry (data.state _) ((t ++ [p.val]).reverse ++ z.reverse) *
                (data.dd false m).entry (z ++ [a]))) := by
            rw [map_sumOver]
            refine sumOver_congr E.dim _ fun z _ => ?_
            rw [map_mul]
            simp only [List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append]
        _ = _ := congrArg E.K.complexEmbedding o
        _ = _ := by
            rw [E.rowStringVec_split divides twoPower _ a t p.val hv']
            simp only [map_mul, E.rowPadVec_read divides twoPower p.val p.isLt]
    calc E.K.complexEmbedding (sumOver E.dim (WordNode.dualWord (data.dd false m).word) (fun z =>
          St (t.reverse ++ z.reverse) * (data.dd false m).entry (z ++ [a])))
        = sumOver E.dim (WordNode.dualWord (data.dd false m).word) (fun z =>
            ∑ p : Fin (E.dim (rowPadLetter D DL DR C divides twoPower).1),
              (lam * (scD * star (E.rowPadRead divides twoPower p.val))) *
                (E.K.complexEmbedding ((data.packet (.inr (.inl ⟨false, m⟩))).stateEntry (data.state _)
                  (p.val :: (t.reverse ++ z.reverse))) *
                  E.K.complexEmbedding ((data.dd false m).entry (z ++ [a])))) := by
          rw [map_sumOver]
          refine sumOver_congr E.dim _ fun z hz => ?_
          have r := rel [] (t.reverse ++ z.reverse) List.Forall₂.nil
            (valid_app (valid_dualWord_reverse ht) (valid_reverse_of_dualWord hz))
          simp only [List.nil_append] at r
          rw [map_mul, r, Finset.mul_sum, Finset.sum_mul]
          exact Finset.sum_congr rfl fun p _ => by ring
      _ = ∑ p : Fin (E.dim (rowPadLetter D DL DR C divides twoPower).1),
            (lam * (scD * star (E.rowPadRead divides twoPower p.val))) *
              sumOver E.dim (WordNode.dualWord (data.dd false m).word) (fun z =>
                E.K.complexEmbedding ((data.packet (.inr (.inl ⟨false, m⟩))).stateEntry (data.state _)
                  (p.val :: (t.reverse ++ z.reverse))) *
                  E.K.complexEmbedding ((data.dd false m).entry (z ++ [a]))) := sumOver_pull _ _ _ _
      _ = (lam * E.K.complexEmbedding κ * (scD * gRD)) * (E.K.complexEmbedding ((E.ι (((framedFieldsOf D false).getD
          m.1.1.val fun _ => 0) a) * data.gauge false a ^ (m.1.2.val + 1))) *
            E.K.complexEmbedding (E.rowVecFree divides twoPower (m.1.2.val + 1) a t)) *
            ∑ p : Fin (E.dim (rowPadLetter D DL DR C divides twoPower).1),
              star (E.rowPadRead divides twoPower p.val) * E.rowPadRead divides twoPower p.val := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun p _ => ?_
          rw [term p]
          ring
      _ = _ := by
          rw [E.rowPadRead_norm divides twoPower, mul_one]
          simp only [map_mul, freeVec]

theorem vx_cols (hc : ∀ j, data.str true j =
      WordNode.dualWord (paddedWord D DL DR C (stringLabel C divides twoPower j)))
    (hvt : data.vec true = E.columnVec divides twoPower) (m : NormalState D N true) :
    ∃ St, EvenTableLetters.Realized E (freeWord divides twoPower E data (.inr (.inl ⟨true, m⟩))) St ∧
      VxLaw divides twoPower E data true m St := by
  have hg1 : 1 ≤ m.1.2.val + 1 := Nat.le_add_left 1 _
  have hgN : m.1.2.val + 1 ≤ N := m.1.2.isLt
  have hw : data.word (.inr (.inl ⟨true, m⟩)) =
      WordNode.dualWord (columnFreeWord D DL DR C divides twoPower (m.1.2.val + 1)) ++
        ((columnPadLetter D DL DR C).1, false) :: (data.dd true m).word := by
    rw [data.vxWord, hc, columnWord_eq_free, dualWord_cons, List.append_assoc]
    rfl
  have oldU : ∀ a ∈ WordNode.dualWord (columnFreeWord D DL DR C divides twoPower (m.1.2.val + 1)),
      a.1 ∈ E.oldLetters := old_dualWord (columnFree_old divides twoPower _)
  have basedU : PathChain E.letterPath 1
      (WordNode.dualWord (columnFreeWord D DL DR C divides twoPower (m.1.2.val + 1))) :=
    pathChain_dualWord _ _ (columnFree_based divides twoPower data hc _ hg1 hgN)
  obtain ⟨St, hR, lam, hlam, rel⟩ := realized_dropW oldU basedU (dd_old data true m)
    (dd_based data true m) E.padChainL E.padCapL (fun p => star (E.columnPadRead p.val)) E.weight_capL ((realized_old
        data _).cast hw)
  refine ⟨St, hR, ?_⟩
  obtain ⟨κ, hκ, old⟩ := data.vxValue true m
  obtain ⟨G, hG, hGr⟩ := E.columnPadVec_read divides twoPower
  have hμ : lam * E.K.complexEmbedding κ * G ≠ 0 :=
    mul_ne_zero (mul_ne_zero hlam ((map_ne_zero _).mpr hκ)) hG
  refine (exists_field_const E.K.complexEmbedding
    (fun at' : ℕ × List ℕ => at'.1 < q ∧
      Valid E.dim (freeStr divides twoPower E true (m.1.2.val + 1)) at'.2)
    (fun at' => sumOver E.dim (WordNode.dualWord (data.dd true m).word) (fun z =>
      St (at'.2.reverse ++ z.reverse) * (data.dd true m).entry (z ++ [at'.1])))
    (fun at' => (E.ι (((framedFieldsOf D true).getD m.1.1.val fun _ => 0) at'.1) * data.gauge true at'.1 ^ (m.1.2.val
        + 1)) * freeVec divides twoPower E true (m.1.2.val + 1) at'.1 at'.2)
    _ hμ ?key).elim fun κ' hκH => ?fin
  case fin =>
    obtain ⟨hκ', H⟩ := hκH
    refine ⟨κ', hκ', fun a ha t ht => ?_⟩
    have h := H (a, t) ⟨ha, ht⟩
    simp only at h
    exact h
  case key =>
    rintro ⟨a, t⟩ ⟨ha, ht⟩
    simp only
    change Valid E.dim (columnFreeWord D DL DR C divides twoPower (m.1.2.val + 1)) t at ht
    have term : ∀ p : Fin (E.dim (columnPadLetter D DL DR C).1),
        sumOver E.dim (WordNode.dualWord (data.dd true m).word) (fun z =>
          E.K.complexEmbedding ((data.packet (.inr (.inl ⟨true, m⟩))).stateEntry (data.state _)
            (t.reverse ++ p.val :: z.reverse)) * E.K.complexEmbedding ((data.dd true m).entry (z ++ [a]))) =
        E.K.complexEmbedding κ * (E.K.complexEmbedding ((E.ι (((framedFieldsOf D true).getD m.1.1.val fun _ => 0) a) *
            data.gauge true a ^ (m.1.2.val + 1))) *
          ((G * E.columnPadRead p.val) *
            E.K.complexEmbedding (E.columnVecFree divides twoPower (m.1.2.val + 1) a t))) := by
      intro p
      have hv' : Valid E.dim (WordNode.dualWord (paddedWord D DL DR C (stringLabel C divides twoPower
          (m.1.2.val + 1)))) (p.val :: t) := by
        rw [columnWord_eq_free]
        exact valid_cons p.isLt ht
      have hv : Valid E.dim (data.str true (m.1.2.val + 1)) (p.val :: t) := by
        rw [hc]; exact hv'
      have o := old a ha (p.val :: t) hv
      rw [hvt] at o
      calc sumOver E.dim (WordNode.dualWord (data.dd true m).word) (fun z =>
            E.K.complexEmbedding ((data.packet (.inr (.inl ⟨true, m⟩))).stateEntry (data.state _)
              (t.reverse ++ p.val :: z.reverse)) * E.K.complexEmbedding ((data.dd true m).entry (z ++ [a])))
          = E.K.complexEmbedding (sumOver E.dim (WordNode.dualWord (data.dd true m).word) (fun z =>
              (data.packet (.inr (.inl ⟨true, m⟩))).stateEntry (data.state _) ((p.val :: t).reverse ++ z.reverse) *
                (data.dd true m).entry (z ++ [a]))) := by
            rw [map_sumOver]
            refine sumOver_congr E.dim _ fun z _ => ?_
            rw [map_mul]
            simp only [List.reverse_cons, List.append_assoc, List.singleton_append]
        _ = _ := congrArg E.K.complexEmbedding o
        _ = _ := by
            rw [E.columnVec_split divides twoPower _ a t p.val hv']
            simp only [map_mul, hGr p.val p.isLt]
    calc E.K.complexEmbedding (sumOver E.dim (WordNode.dualWord (data.dd true m).word) (fun z =>
          St (t.reverse ++ z.reverse) * (data.dd true m).entry (z ++ [a])))
        = sumOver E.dim (WordNode.dualWord (data.dd true m).word) (fun z =>
            ∑ p : Fin (E.dim (columnPadLetter D DL DR C).1),
              (lam * star (E.columnPadRead p.val)) *
                (E.K.complexEmbedding ((data.packet (.inr (.inl ⟨true, m⟩))).stateEntry (data.state _)
                  (t.reverse ++ p.val :: z.reverse)) *
                  E.K.complexEmbedding ((data.dd true m).entry (z ++ [a])))) := by
          rw [map_sumOver]
          refine sumOver_congr E.dim _ fun z hz => ?_
          have r := rel t.reverse z.reverse (valid_dualWord_reverse ht) (valid_reverse_of_dualWord hz)
          rw [map_mul, r, Finset.mul_sum, Finset.sum_mul]
          exact Finset.sum_congr rfl fun p _ => by ring
      _ = ∑ p : Fin (E.dim (columnPadLetter D DL DR C).1),
            (lam * star (E.columnPadRead p.val)) *
              sumOver E.dim (WordNode.dualWord (data.dd true m).word) (fun z =>
                E.K.complexEmbedding ((data.packet (.inr (.inl ⟨true, m⟩))).stateEntry (data.state _)
                  (t.reverse ++ p.val :: z.reverse)) *
                  E.K.complexEmbedding ((data.dd true m).entry (z ++ [a]))) := sumOver_pull _ _ _ _
      _ = (lam * E.K.complexEmbedding κ * G) * (E.K.complexEmbedding ((E.ι (((framedFieldsOf D true).getD m.1.1.val
          fun _ => 0) a) * data.gauge true a ^ (m.1.2.val + 1))) *
            E.K.complexEmbedding (E.columnVecFree divides twoPower (m.1.2.val + 1) a t)) *
            ∑ p : Fin (E.dim (columnPadLetter D DL DR C).1),
              star (E.columnPadRead p.val) * E.columnPadRead p.val := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun p _ => ?_
          rw [term p]
          ring
      _ = _ := by
          rw [E.columnPadRead_norm, mul_one]
          simp only [map_mul, freeVec]

/-- Pulling a finite sum out of a double sum over assignments. -/
theorem sumOver2_pull (dim : ℕ → ℕ) {ι : Type} (s : Finset ι) (A B : Word) (F : ι → List ℕ → List ℕ → ℂ) :
    sumOver dim A (fun w => sumOver dim B (fun w' => ∑ i ∈ s, F i w w')) =
      ∑ i ∈ s, sumOver dim A (fun w => sumOver dim B (F i w)) := by
  rw [← sumOver_finset_sum]
  congr 1
  funext w
  exact sumOver_finset_sum dim s B (fun i => F i w)

/-! ### The edge coupon -/

theorem edge_law (hs : ∀ j, data.str false j = rowStringWord D DL DR C divides twoPower j)
    (hc : ∀ j, data.str true j =
      WordNode.dualWord (paddedWord D DL DR C (stringLabel C divides twoPower j)))
    (hvf : data.vec false = E.rowStringVec divides twoPower) (hvt : data.vec true = E.columnVec divides twoPower)
    (hN : 1 ≤ N) :
    ∃ St, EvenTableLetters.Realized E (freeWord divides twoPower E data (.inr (.inr ()))) St ∧
      EdgeLaw divides twoPower E data St := by
  have hw : data.word (.inr (.inr ())) = [] ++ columnPadLetter D DL DR C ::
      (columnFreeWord D DL DR C divides twoPower 1 ++
        (rowFreeWord D DL DR C divides twoPower 1 ++ [rowPadLetter D DL DR C divides twoPower])) := by
    rw [data.edgeWord, hs, hc, columnWord_eq_free, rowStringWord_eq_free]
    rfl
  have oldR : ∀ a ∈ rowFreeWord D DL DR C divides twoPower 1 ++ [rowPadLetter D DL DR C divides twoPower],
      a.1 ∈ E.oldLetters := by
    rw [← rowStringWord_eq_free]; exact E.rowStringWord_old divides twoPower 1
  have basedR : PathChain E.letterPath 1
      (rowFreeWord D DL DR C divides twoPower 1 ++ [rowPadLetter D DL DR C divides twoPower]) := by
    rw [← rowStringWord_eq_free, ← hs]; exact data.strBased false 1 le_rfl hN
  obtain ⟨St₁, hR₁, lam₁, hlam₁, rel₁⟩ := realized_dropW (by simp) (pathChain_nil _)
    (old_append (columnFree_old divides twoPower 1) oldR)
    (pathChain_append_one _ (columnFree_based divides twoPower data hc 1 le_rfl hN) basedR)
    E.padChainLd E.padCapLd (fun p => scD * E.columnPadRead p.val) E.weight_capLd ((realized_old data _).cast hw)
  have hw₁ : [] ++ (columnFreeWord D DL DR C divides twoPower 1 ++
      (rowFreeWord D DL DR C divides twoPower 1 ++ [rowPadLetter D DL DR C divides twoPower])) =
      (columnFreeWord D DL DR C divides twoPower 1 ++ rowFreeWord D DL DR C divides twoPower 1) ++
        rowPadLetter D DL DR C divides twoPower :: [] := by simp
  obtain ⟨St₂, hR₂, lam₂, hlam₂, rel₂⟩ := realized_dropW
    (old_append (columnFree_old divides twoPower 1) (rowFree_old divides twoPower 1))
    (pathChain_append_one _ (columnFree_based divides twoPower data hc 1 le_rfl hN)
      (rowFree_based divides twoPower data hs 1 le_rfl hN)) (by simp) (pathChain_nil _)
    (E.padChainR divides twoPower) (E.padCapR divides twoPower) (fun p => E.rowPadRead divides twoPower p.val)
      (E.weight_capR divides twoPower) (hR₁.cast hw₁)
  refine ⟨St₂, hR₂.cast (List.append_nil _), ?_⟩
  obtain ⟨κ, hκ, old⟩ := data.edgeValue
  obtain ⟨G, hG, hGr⟩ := E.columnPadVec_read divides twoPower
  have hgR : gRD ≠ 0 := Units.ne_zero _
  have hμ : lam₂ * lam₁ * (scD / (G * gRD)) * E.K.complexEmbedding κ ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero hlam₂ hlam₁)
      (div_ne_zero (emptyDualScale_ne_zero _ _) (mul_ne_zero hG hgR))) ((map_ne_zero _).mpr hκ)
  refine (exists_field_const E.K.complexEmbedding
    (fun xy : ℕ × ℕ => xy.1 < q ∧ xy.2 < q)
    (fun xy => data.gauge false xy.1 * data.gauge true xy.2 *
      sumOver E.dim (freeStr divides twoPower E true 1) (fun w =>
        sumOver E.dim (freeStr divides twoPower E false 1) (fun w' =>
          freeVec divides twoPower E true 1 xy.2 w * St₂ (w ++ w') * freeVec divides twoPower E false 1 xy.1 w')))
    (fun xy => E.ι (framedBlock D xy.1 xy.2 ^ 2)) _ hμ ?key).elim fun κ' hκH => ?fin
  case fin =>
    obtain ⟨hκ', H⟩ := hκH
    exact ⟨κ', hκ', fun x y hx hy => H (x, y) ⟨hx, hy⟩⟩
  case key =>
    rintro ⟨x, y⟩ ⟨hx, hy⟩
    simp only
    let Φ : Fin (E.dim (columnPadLetter D DL DR C).1) → Fin (E.dim (rowPadLetter D DL DR C divides twoPower).1) → ℂ :=
      fun p b => sumOver E.dim (columnFreeWord D DL DR C divides twoPower 1) (fun w =>
        sumOver E.dim (rowFreeWord D DL DR C divides twoPower 1) (fun w' =>
          (E.K.complexEmbedding (E.columnPadVec divides twoPower p.val) *
            E.K.complexEmbedding (E.columnVecFree divides twoPower 1 y w)) *
          E.K.complexEmbedding (((data.packet (.inr (.inr ()))).stateEntry (data.state (.inr (.inr ())))) (p.val :: (w
              ++ (w' ++ [b.val])))) *
          (E.K.complexEmbedding (E.rowVecFree divides twoPower 1 x w') *
            E.K.complexEmbedding (E.rowPadVec divides twoPower b.val))))
    have hcons : ∀ (F : List ℕ → ℂ), sumOver E.dim (columnPadLetter D DL DR C ::
        columnFreeWord D DL DR C divides twoPower 1) F =
        ∑ p : Fin (E.dim (columnPadLetter D DL DR C).1),
          sumOver E.dim (columnFreeWord D DL DR C divides twoPower 1) (fun w => F (p.val :: w)) := fun _ => rfl
    have hsnoc : ∀ (F : List ℕ → ℂ), sumOver E.dim (rowFreeWord D DL DR C divides twoPower 1 ++
        [rowPadLetter D DL DR C divides twoPower]) F =
        sumOver E.dim (rowFreeWord D DL DR C divides twoPower 1) (fun w' =>
          ∑ b : Fin (E.dim (rowPadLetter D DL DR C divides twoPower).1), F (w' ++ [b.val])) := by
      intro F
      rw [sumOver_append_word]
      rfl
    have hold : E.K.complexEmbedding (data.gauge false x) * E.K.complexEmbedding (data.gauge true y) *
        ∑ p, ∑ b, Φ p b = E.K.complexEmbedding κ * E.K.complexEmbedding (E.ι (framedBlock D x y ^ 2)) := by
      have o := congrArg E.K.complexEmbedding (old x y hx hy)
      simp only [map_mul, map_sumOver] at o
      rw [← o]
      congr 1
      rw [hc, hs, hvf, hvt, columnWord_eq_free, rowStringWord_eq_free, hcons]
      refine Finset.sum_congr rfl fun p _ => ?_
      simp only [hsnoc]
      simp only [Φ]
      rw [← sumOver2_pull]
      refine sumOver_congr E.dim _ fun w hw => sumOver_congr E.dim _ fun w' hw' => ?_
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [E.columnVec_split divides twoPower 1 y w p.val (by
          rw [columnWord_eq_free]; exact valid_cons p.isLt hw),
        E.rowStringVec_split divides twoPower 1 x w' b.val (by
          rw [rowStringWord_eq_free]; exact valid_app hw' (valid_cons b.isLt List.Forall₂.nil))]
      simp only [map_mul, List.cons_append]
    have pt : ∀ w, Valid E.dim (columnFreeWord D DL DR C divides twoPower 1) w →
        ∀ w', Valid E.dim (rowFreeWord D DL DR C divides twoPower 1) w' →
        E.K.complexEmbedding (E.columnVecFree divides twoPower 1 y w) * E.K.complexEmbedding (St₂ (w ++ w')) *
          E.K.complexEmbedding (E.rowVecFree divides twoPower 1 x w') =
        ∑ p : Fin (E.dim (columnPadLetter D DL DR C).1), ∑ b : Fin (E.dim (rowPadLetter D DL DR C divides twoPower).1),
          (lam₂ * lam₁ * (scD / (G * gRD))) *
            ((E.K.complexEmbedding (E.columnPadVec divides twoPower p.val) *
              E.K.complexEmbedding (E.columnVecFree divides twoPower 1 y w)) *
            E.K.complexEmbedding (((data.packet (.inr (.inr ()))).stateEntry (data.state (.inr (.inr ())))) (p.val ::
                (w ++ (w' ++ [b.val])))) *
            (E.K.complexEmbedding (E.rowVecFree divides twoPower 1 x w') *
              E.K.complexEmbedding (E.rowPadVec divides twoPower b.val))) := by
      intro w hw w' hw'
      have r₂ := rel₂ (w ++ w') [] (valid_app hw hw') List.Forall₂.nil
      simp only [List.append_nil, List.append_assoc] at r₂
      have r₁ : ∀ b : Fin (E.dim (rowPadLetter D DL DR C divides twoPower).1),
          E.K.complexEmbedding (St₁ (w ++ (w' ++ [b.val]))) =
            lam₁ * ∑ p : Fin (E.dim (columnPadLetter D DL DR C).1),
              (scD * E.columnPadRead p.val) * E.K.complexEmbedding (((data.packet (.inr (.inr ()))).stateEntry
                  (data.state (.inr (.inr ())))) (p.val :: (w ++ (w' ++ [b.val])))) := by
        intro b
        have r := rel₁ [] ((w ++ w') ++ [b.val]) List.Forall₂.nil (by
          rw [List.append_assoc]
          exact valid_app hw (valid_app hw' (valid_cons b.isLt List.Forall₂.nil)))
        simp only [List.nil_append, List.append_assoc] at r
        exact r
      rw [r₂]
      simp only [r₁, hGr _ (Fin.isLt _), E.rowPadVec_read divides twoPower _ (Fin.isLt _)]
      simp only [Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun b _ => ?_
      field_simp
    calc E.K.complexEmbedding (data.gauge false x * data.gauge true y *
          sumOver E.dim (freeStr divides twoPower E true 1) (fun w =>
            sumOver E.dim (freeStr divides twoPower E false 1) (fun w' =>
              freeVec divides twoPower E true 1 y w * St₂ (w ++ w') * freeVec divides twoPower E false 1 x w')))
        = E.K.complexEmbedding (data.gauge false x) * E.K.complexEmbedding (data.gauge true y) *
            sumOver E.dim (columnFreeWord D DL DR C divides twoPower 1) (fun w =>
              sumOver E.dim (rowFreeWord D DL DR C divides twoPower 1) (fun w' =>
                ∑ p : Fin (E.dim (columnPadLetter D DL DR C).1),
                  ∑ b : Fin (E.dim (rowPadLetter D DL DR C divides twoPower).1),
                    (lam₂ * lam₁ * (scD / (G * gRD))) *
                      ((E.K.complexEmbedding (E.columnPadVec divides twoPower p.val) *
                        E.K.complexEmbedding (E.columnVecFree divides twoPower 1 y w)) *
                      E.K.complexEmbedding (((data.packet (.inr (.inr ()))).stateEntry (data.state (.inr (.inr ()))))
                          (p.val :: (w ++ (w' ++ [b.val])))) *
                      (E.K.complexEmbedding (E.rowVecFree divides twoPower 1 x w') *
                        E.K.complexEmbedding (E.rowPadVec divides twoPower b.val))))) := by
          simp only [map_mul, map_sumOver, freeVec, freeStr]
          refine congrArg (fun S => E.K.complexEmbedding (data.gauge false x) *
            E.K.complexEmbedding (data.gauge true y) * S) ?_
          exact sumOver_congr _ _ fun w hw => sumOver_congr _ _ fun w' hw' => pt w hw w' hw'
      _ = E.K.complexEmbedding (data.gauge false x) * E.K.complexEmbedding (data.gauge true y) *
            ((lam₂ * lam₁ * (scD / (G * gRD))) * ∑ p, ∑ b, Φ p b) := by
          refine congrArg (fun S => E.K.complexEmbedding (data.gauge false x) *
            E.K.complexEmbedding (data.gauge true y) * S) ?_
          simp only [sumOver_finset_sum, sumOver_mul_left, Finset.mul_sum, Φ]
      _ = _ := by
          rw [mul_assoc (lam₂ * lam₁ * (scD / (G * gRD))), ← hold]
          ring

theorem predGrade_succ_bounds (j : Fin N) : 1 ≤ predGrade N (j.val + 1) ∧ predGrade N (j.val + 1) ≤ N := by
  have hj := j.isLt
  unfold predGrade
  split_ifs with h <;> omega

theorem jn_rows (hs : ∀ j, data.str false j = rowStringWord D DL DR C divides twoPower j)
    (hvf : data.vec false = E.rowStringVec divides twoPower) (j : Fin N) :
    ∃ St, EvenTableLetters.Realized E (freeWord divides twoPower E data (.inl (false, j))) St ∧
      JnLaw divides twoPower E false j St := by
  have hN : 1 ≤ N := Nat.succ_le_of_lt (Nat.zero_lt_of_lt j.isLt)
  obtain ⟨hp1, hpN⟩ := predGrade_succ_bounds j
  have ha1 : 1 ≤ j.val + 1 := Nat.le_add_left 1 _
  have haN : j.val + 1 ≤ N := j.isLt
  -- the pieces
  have bU := rowFree_based divides twoPower data hs (j.val + 1) ha1 haN
  have b1 := rowFree_based divides twoPower data hs 1 le_rfl hN
  have bp := rowFree_based divides twoPower data hs _ hp1 hpN
  have bR1 : PathChain E.letterPath 1 (WordNode.dualWord (rowStringWord D DL DR C divides twoPower 1)) :=
    pathChain_dualWord _ _ (by rw [← hs]; exact data.strBased false 1 le_rfl hN)
  have bRp : PathChain E.letterPath 1
      (WordNode.dualWord (rowStringWord D DL DR C divides twoPower (predGrade N (j.val + 1)))) :=
    pathChain_dualWord _ _ (by rw [← hs]; exact data.strBased false _ hp1 hpN)
  have oR : ∀ k, ∀ a ∈ WordNode.dualWord (rowStringWord D DL DR C divides twoPower k), a.1 ∈ E.oldLetters :=
    fun k => old_dualWord (E.rowStringWord_old divides twoPower k)
  have eR : ∀ k, WordNode.dualWord (rowStringWord D DL DR C divides twoPower k) =
      ((rowPadLetter D DL DR C divides twoPower).1, true) ::
        WordNode.dualWord (rowFreeWord D DL DR C divides twoPower k) := fun k => by
    rw [rowStringWord_eq_free, dualWord_snoc]
    rfl
  have hw : data.word (.inl (false, j)) = rowFreeWord D DL DR C divides twoPower (j.val + 1) ++
      rowPadLetter D DL DR C divides twoPower ::
        (WordNode.dualWord (rowStringWord D DL DR C divides twoPower 1) ++
          WordNode.dualWord (rowStringWord D DL DR C divides twoPower (predGrade N (j.val + 1)))) := by
    rw [data.jnWord, hs, hs, hs, rowStringWord_eq_free D DL DR C divides twoPower (j.val + 1), List.append_assoc]
    rfl
  obtain ⟨St₁, hR₁, lam₁, hlam₁, rel₁⟩ := realized_dropW (rowFree_old divides twoPower _) bU
    (old_append (oR 1) (oR _)) (pathChain_append_one _ bR1 bRp)
    (E.padChainR divides twoPower) (E.padCapR divides twoPower) (fun p => E.rowPadRead divides twoPower p.val)
      (E.weight_capR divides twoPower) ((realized_old data _).cast hw)
  have hw₁ : rowFreeWord D DL DR C divides twoPower (j.val + 1) ++
      (WordNode.dualWord (rowStringWord D DL DR C divides twoPower 1) ++
        WordNode.dualWord (rowStringWord D DL DR C divides twoPower (predGrade N (j.val + 1)))) =
      rowFreeWord D DL DR C divides twoPower (j.val + 1) ++ ((rowPadLetter D DL DR C divides twoPower).1, true) ::
        (WordNode.dualWord (rowFreeWord D DL DR C divides twoPower 1) ++
          WordNode.dualWord (rowStringWord D DL DR C divides twoPower (predGrade N (j.val + 1)))) := by
    rw [eR 1]
    rfl
  have o₂ : ∀ a ∈ WordNode.dualWord (rowFreeWord D DL DR C divides twoPower 1) ++
      WordNode.dualWord (rowStringWord D DL DR C divides twoPower (predGrade N (j.val + 1))), a.1 ∈ E.oldLetters :=
    old_append (old_dualWord (rowFree_old divides twoPower 1)) (oR _)
  obtain ⟨St₂, hR₂, lam₂, hlam₂, rel₂⟩ := realized_dropW (rowFree_old divides twoPower _) bU
    o₂ (pathChain_append_one _ (pathChain_dualWord _ _ b1) bRp)
    (E.padChainRd divides twoPower) (E.padCapRd divides twoPower) (fun p => scD * star (E.rowPadRead divides twoPower
        p.val))
      (E.weight_capRd divides twoPower) (hR₁.cast hw₁)
  have hw₂ : rowFreeWord D DL DR C divides twoPower (j.val + 1) ++
      (WordNode.dualWord (rowFreeWord D DL DR C divides twoPower 1) ++
        WordNode.dualWord (rowStringWord D DL DR C divides twoPower (predGrade N (j.val + 1)))) =
      (rowFreeWord D DL DR C divides twoPower (j.val + 1) ++
        WordNode.dualWord (rowFreeWord D DL DR C divides twoPower 1)) ++
        ((rowPadLetter D DL DR C divides twoPower).1, true) ::
          WordNode.dualWord (rowFreeWord D DL DR C divides twoPower (predGrade N (j.val + 1))) := by
    rw [eR, List.append_assoc]
  obtain ⟨St₃, hR₃, lam₃, hlam₃, rel₃⟩ := realized_dropW
    (old_append (rowFree_old divides twoPower _) (old_dualWord (rowFree_old divides twoPower 1)))
    (pathChain_append_one _ bU (pathChain_dualWord _ _ b1))
    (old_dualWord (rowFree_old divides twoPower _)) (pathChain_dualWord _ _ bp)
    (E.padChainRd divides twoPower) (E.padCapRd divides twoPower) (fun p => scD * star (E.rowPadRead divides twoPower
        p.val))
      (E.weight_capRd divides twoPower) (hR₂.cast hw₂)
  refine ⟨St₃, hR₃.cast (List.append_assoc _ _ _), ?_⟩
  obtain ⟨κ, hκ, old⟩ := data.jnValue false j
  have hgR : gRD ≠ 0 := Units.ne_zero _
  have hsc : scD ≠ 0 := emptyDualScale_ne_zero _ _
  let c : ℂ := lam₃ * lam₂ * lam₁ / gRD
  have hμ : c * E.K.complexEmbedding κ * ((scD * gRD) * (scD * gRD)) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (div_ne_zero (mul_ne_zero (mul_ne_zero hlam₃ hlam₂) hlam₁) hgR)
      ((map_ne_zero _).mpr hκ)) (mul_ne_zero (mul_ne_zero hsc hgR) (mul_ne_zero hsc hgR))
  refine (exists_field_const E.K.complexEmbedding
    (fun a : ℕ × List ℕ × List ℕ => a.1 < q ∧ Valid E.dim (freeStr divides twoPower E false 1) a.2.1 ∧
      Valid E.dim (freeStr divides twoPower E false (predGrade N (j.val + 1))) a.2.2)
    (fun a => sumOver E.dim (freeStr divides twoPower E false (j.val + 1)) (fun y =>
      St₃ (y ++ (a.2.1.reverse ++ a.2.2.reverse)) * freeVec divides twoPower E false (j.val + 1) a.1 y))
    (fun a => freeVec divides twoPower E false 1 a.1 a.2.1 *
      freeVec divides twoPower E false (predGrade N (j.val + 1)) a.1 a.2.2) _ hμ ?key).elim fun κ' hκH => ?fin
  case fin =>
    obtain ⟨hκ', H⟩ := hκH
    exact ⟨κ', hκ', fun x hx w y'' hw hy => H (x, w, y'') ⟨hx, hw, hy⟩⟩
  case key =>
    rintro ⟨x, w, y''⟩ ⟨hx, hw, hy⟩
    simp only
    change Valid E.dim (rowFreeWord D DL DR C divides twoPower 1) w at hw
    change Valid E.dim (rowFreeWord D DL DR C divides twoPower (predGrade N (j.val + 1))) y'' at hy
    -- the old law at the padded strings, read in ℂ
    let Ψ : Fin (E.dim (rowPadLetter D DL DR C divides twoPower).1) →
        Fin (E.dim (rowPadLetter D DL DR C divides twoPower).1) → ℂ := fun a b =>
      sumOver E.dim (rowFreeWord D DL DR C divides twoPower (j.val + 1)) (fun y =>
        ∑ p : Fin (E.dim (rowPadLetter D DL DR C divides twoPower).1),
          E.K.complexEmbedding (((data.packet (.inl (false, j))).stateEntry (data.state (.inl (false, j)))) (y ++
              p.val :: a.val :: (w.reverse ++ b.val :: y''.reverse))) *
            (E.K.complexEmbedding (E.rowVecFree divides twoPower (j.val + 1) x y) *
              E.K.complexEmbedding (E.rowPadVec divides twoPower p.val)))
    have hΨ : ∀ a b, Ψ a b = E.K.complexEmbedding κ *
        ((E.K.complexEmbedding (E.rowVecFree divides twoPower 1 x w) * (gRD * E.rowPadRead divides twoPower a.val)) *
          (E.K.complexEmbedding (E.rowVecFree divides twoPower (predGrade N (j.val + 1)) x y'') *
            (gRD * E.rowPadRead divides twoPower b.val))) := by
      intro a b
      have v1 : Valid E.dim (data.str false 1) (w ++ [a.val]) := by
        rw [hs, rowStringWord_eq_free]; exact valid_app hw (valid_cons a.isLt List.Forall₂.nil)
      have vp : Valid E.dim (data.str false (predGrade N (j.val + 1))) (y'' ++ [b.val]) := by
        rw [hs, rowStringWord_eq_free]; exact valid_app hy (valid_cons b.isLt List.Forall₂.nil)
      have o := congrArg E.K.complexEmbedding (old x hx (w ++ [a.val]) (y'' ++ [b.val]) v1 vp)
      rw [hs, hvf, rowStringWord_eq_free, sumOver_append_word, map_sumOver] at o
      simp only [sumOver_singleton] at o
      rw [E.rowStringVec_split divides twoPower 1 x w a.val (by rw [← hs]; exact v1),
        E.rowStringVec_split divides twoPower _ x y'' b.val (by rw [← hs]; exact vp)] at o
      simp only [map_mul, E.rowPadVec_read divides twoPower _ (Fin.isLt _)] at o
      rw [← o]
      refine sumOver_congr E.dim _ fun y hy' => ?_
      rw [map_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [E.rowStringVec_split divides twoPower _ x y p.val (by
        rw [rowStringWord_eq_free]; exact valid_app hy' (valid_cons p.isLt List.Forall₂.nil))]
      simp only [map_mul, List.reverse_append, List.reverse_singleton, List.cons_append, List.append_assoc,
        List.nil_append]
    have hn := E.rowPadRead_norm divides twoPower
    have pt : ∀ y, Valid E.dim (rowFreeWord D DL DR C divides twoPower (j.val + 1)) y →
        E.K.complexEmbedding (St₃ (y ++ (w.reverse ++ y''.reverse))) *
          E.K.complexEmbedding (E.rowVecFree divides twoPower (j.val + 1) x y) =
        ∑ b : Fin (E.dim (rowPadLetter D DL DR C divides twoPower).1),
          ∑ a : Fin (E.dim (rowPadLetter D DL DR C divides twoPower).1),
            (c * (scD * star (E.rowPadRead divides twoPower b.val)) * (scD * star (E.rowPadRead divides twoPower
                a.val))) *
              ∑ p : Fin (E.dim (rowPadLetter D DL DR C divides twoPower).1),
                E.K.complexEmbedding (((data.packet (.inl (false, j))).stateEntry (data.state (.inl (false, j)))) (y
                    ++ p.val :: a.val :: (w.reverse ++ b.val :: y''.reverse))) *
                  (E.K.complexEmbedding (E.rowVecFree divides twoPower (j.val + 1) x y) *
                    E.K.complexEmbedding (E.rowPadVec divides twoPower p.val)) := by
      intro y hy'
      have r₃ := rel₃ (y ++ w.reverse) y''.reverse (valid_app hy' (valid_dualWord_reverse hw))
        (valid_dualWord_reverse hy)
      simp only [List.append_assoc] at r₃
      have r₂ : ∀ b : Fin (E.dim (rowPadLetter D DL DR C divides twoPower).1),
          E.K.complexEmbedding (St₂ (y ++ (w.reverse ++ b.val :: y''.reverse))) =
            lam₂ * ∑ a : Fin (E.dim (rowPadLetter D DL DR C divides twoPower).1), (scD * star (E.rowPadRead divides
                twoPower a.val)) *
              E.K.complexEmbedding (St₁ (y ++ a.val :: (w.reverse ++ b.val :: y''.reverse))) := by
        intro b
        have h := rel₂ y (w.reverse ++ b.val :: y''.reverse) hy' (valid_app (valid_dualWord_reverse hw) (by
          rw [eR]; exact valid_cons b.isLt (valid_dualWord_reverse hy)))
        exact h
      have r₁ : ∀ a b : Fin (E.dim (rowPadLetter D DL DR C divides twoPower).1),
          E.K.complexEmbedding (St₁ (y ++ a.val :: (w.reverse ++ b.val :: y''.reverse))) =
            lam₁ * ∑ p : Fin (E.dim (rowPadLetter D DL DR C divides twoPower).1), E.rowPadRead divides twoPower p.val *
              E.K.complexEmbedding (((data.packet (.inl (false, j))).stateEntry (data.state (.inl (false, j)))) (y ++
                  p.val :: a.val :: (w.reverse ++ b.val :: y''.reverse))) := by
        intro a b
        have h := rel₁ y (a.val :: (w.reverse ++ b.val :: y''.reverse)) hy' (by
          change Valid E.dim _ ((a.val :: w.reverse) ++ (b.val :: y''.reverse))
          rw [eR, eR]
          exact valid_app (valid_cons a.isLt (valid_dualWord_reverse hw))
            (valid_cons b.isLt (valid_dualWord_reverse hy)))
        exact h
      rw [r₃]
      simp only [r₂, r₁, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun p _ => ?_
      rw [E.rowPadVec_read divides twoPower p.val p.isLt]
      simp only [c]
      field_simp
    calc E.K.complexEmbedding (sumOver E.dim (freeStr divides twoPower E false (j.val + 1)) (fun y =>
          St₃ (y ++ (w.reverse ++ y''.reverse)) * freeVec divides twoPower E false (j.val + 1) x y))
        = sumOver E.dim (rowFreeWord D DL DR C divides twoPower (j.val + 1)) (fun y =>
            ∑ b : Fin (E.dim (rowPadLetter D DL DR C divides twoPower).1),
              ∑ a : Fin (E.dim (rowPadLetter D DL DR C divides twoPower).1),
                (c * (scD * star (E.rowPadRead divides twoPower b.val)) * (scD * star (E.rowPadRead divides twoPower
                    a.val))) *
                  ∑ p : Fin (E.dim (rowPadLetter D DL DR C divides twoPower).1),
                    E.K.complexEmbedding (((data.packet (.inl (false, j))).stateEntry (data.state (.inl (false, j))))
                        (y ++ p.val :: a.val :: (w.reverse ++ b.val :: y''.reverse))) *
                      (E.K.complexEmbedding (E.rowVecFree divides twoPower (j.val + 1) x y) *
                        E.K.complexEmbedding (E.rowPadVec divides twoPower p.val))) := by
          rw [map_sumOver]
          exact sumOver_congr _ _ fun y hy' => by rw [map_mul]; exact pt y hy'
      _ = ∑ b : Fin (E.dim (rowPadLetter D DL DR C divides twoPower).1),
            ∑ a : Fin (E.dim (rowPadLetter D DL DR C divides twoPower).1),
              (c * (scD * star (E.rowPadRead divides twoPower b.val)) * (scD * star (E.rowPadRead divides twoPower
                  a.val))) * Ψ a b := by
          rw [sumOver_finset_sum]
          refine Finset.sum_congr rfl fun b _ => ?_
          rw [sumOver_finset_sum]
          exact Finset.sum_congr rfl fun a _ => sumOver_mul_left _ _ _ _
      _ = ∑ b : Fin (E.dim (rowPadLetter D DL DR C divides twoPower).1),
            ∑ a : Fin (E.dim (rowPadLetter D DL DR C divides twoPower).1),
              (c * E.K.complexEmbedding κ * ((scD * gRD) * (scD * gRD)) *
                (E.K.complexEmbedding (E.rowVecFree divides twoPower 1 x w) *
                  E.K.complexEmbedding (E.rowVecFree divides twoPower (predGrade N (j.val + 1)) x y''))) *
                (star (E.rowPadRead divides twoPower b.val) * E.rowPadRead divides twoPower b.val) * (star
                    (E.rowPadRead divides twoPower a.val) * E.rowPadRead divides twoPower a.val) := by
          refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => ?_
          rw [hΨ]
          ring
      _ = _ := by
          rw [Finset.sum_congr rfl fun b _ => (Finset.mul_sum _ _ _).symm, ← Finset.sum_mul, ← Finset.mul_sum]
          rw [hn]
          simp only [freeVec, map_mul]
          ring

theorem jn_cols (hc : ∀ j, data.str true j =
      WordNode.dualWord (paddedWord D DL DR C (stringLabel C divides twoPower j)))
    (hvt : data.vec true = E.columnVec divides twoPower) (j : Fin N) :
    ∃ St, EvenTableLetters.Realized E (freeWord divides twoPower E data (.inl (true, j))) St ∧
      JnLaw divides twoPower E true j St := by
  have hN : 1 ≤ N := Nat.succ_le_of_lt (Nat.zero_lt_of_lt j.isLt)
  obtain ⟨hp1, hpN⟩ := predGrade_succ_bounds j
  have ha1 : 1 ≤ j.val + 1 := Nat.le_add_left 1 _
  have haN : j.val + 1 ≤ N := j.isLt
  have bU := columnFree_based divides twoPower data hc (j.val + 1) ha1 haN
  have b1 := columnFree_based divides twoPower data hc 1 le_rfl hN
  have bp := columnFree_based divides twoPower data hc _ hp1 hpN
  have eC : ∀ k, WordNode.dualWord (data.str true k) =
      WordNode.dualWord (columnFreeWord D DL DR C divides twoPower k) ++ [((columnPadLetter D DL DR C).1, false)] :=
    fun k => by
      rw [hc, columnWord_eq_free, dualWord_cons]
      rfl
  have oD : ∀ k, ∀ a ∈ WordNode.dualWord (columnFreeWord D DL DR C divides twoPower k) ++
      [((columnPadLetter D DL DR C).1, false)], a.1 ∈ E.oldLetters := fun k => by
    rw [← eC]; exact old_dualWord (data.strOld true k)
  have bD : ∀ k, 1 ≤ k → k ≤ N → PathChain E.letterPath 1
      (WordNode.dualWord (columnFreeWord D DL DR C divides twoPower k) ++
        [((columnPadLetter D DL DR C).1, false)]) := fun k h1 h2 => by
    rw [← eC]; exact pathChain_dualWord _ _ (data.strBased true k h1 h2)
  have hw : data.word (.inl (true, j)) = [] ++ columnPadLetter D DL DR C ::
      (columnFreeWord D DL DR C divides twoPower (j.val + 1) ++
        ((WordNode.dualWord (columnFreeWord D DL DR C divides twoPower 1) ++
            [((columnPadLetter D DL DR C).1, false)]) ++
          (WordNode.dualWord (columnFreeWord D DL DR C divides twoPower (predGrade N (j.val + 1))) ++
            [((columnPadLetter D DL DR C).1, false)]))) := by
    rw [data.jnWord, eC, eC, hc, columnWord_eq_free]
    rfl
  obtain ⟨St₁, hR₁, lam₁, hlam₁, rel₁⟩ := realized_dropW (by simp) (pathChain_nil _)
    (old_append (columnFree_old divides twoPower _) (old_append (oD 1) (oD _)))
    (pathChain_append_one _ bU (pathChain_append_one _ (bD 1 le_rfl hN) (bD _ hp1 hpN)))
    E.padChainLd E.padCapLd (fun p => scD * E.columnPadRead p.val) E.weight_capLd ((realized_old data _).cast hw)
  have hw₁ : [] ++ (columnFreeWord D DL DR C divides twoPower (j.val + 1) ++
        ((WordNode.dualWord (columnFreeWord D DL DR C divides twoPower 1) ++
            [((columnPadLetter D DL DR C).1, false)]) ++
          (WordNode.dualWord (columnFreeWord D DL DR C divides twoPower (predGrade N (j.val + 1))) ++
            [((columnPadLetter D DL DR C).1, false)]))) =
      (columnFreeWord D DL DR C divides twoPower (j.val + 1) ++
        WordNode.dualWord (columnFreeWord D DL DR C divides twoPower 1)) ++
        ((columnPadLetter D DL DR C).1, false) ::
          (WordNode.dualWord (columnFreeWord D DL DR C divides twoPower (predGrade N (j.val + 1))) ++
            [((columnPadLetter D DL DR C).1, false)]) := by simp
  obtain ⟨St₂, hR₂, lam₂, hlam₂, rel₂⟩ := realized_dropW
    (old_append (columnFree_old divides twoPower _) (old_dualWord (columnFree_old divides twoPower 1)))
    (pathChain_append_one _ bU (pathChain_dualWord _ _ b1)) (oD _) (bD _ hp1 hpN)
    E.padChainL E.padCapL (fun p => star (E.columnPadRead p.val)) E.weight_capL (hR₁.cast hw₁)
  have hw₂ : (columnFreeWord D DL DR C divides twoPower (j.val + 1) ++
        WordNode.dualWord (columnFreeWord D DL DR C divides twoPower 1)) ++
          (WordNode.dualWord (columnFreeWord D DL DR C divides twoPower (predGrade N (j.val + 1))) ++
            [((columnPadLetter D DL DR C).1, false)]) =
      ((columnFreeWord D DL DR C divides twoPower (j.val + 1) ++
        WordNode.dualWord (columnFreeWord D DL DR C divides twoPower 1)) ++
          WordNode.dualWord (columnFreeWord D DL DR C divides twoPower (predGrade N (j.val + 1)))) ++
        ((columnPadLetter D DL DR C).1, false) :: [] := by simp
  obtain ⟨St₃, hR₃, lam₃, hlam₃, rel₃⟩ := realized_dropW
    (old_append (old_append (columnFree_old divides twoPower _) (old_dualWord (columnFree_old divides twoPower 1)))
      (old_dualWord (columnFree_old divides twoPower _)))
    (pathChain_append_one _ (pathChain_append_one _ bU (pathChain_dualWord _ _ b1))
      (pathChain_dualWord _ _ bp)) (by simp) (pathChain_nil _)
    E.padChainL E.padCapL (fun p => star (E.columnPadRead p.val)) E.weight_capL (hR₂.cast hw₂)
  refine ⟨St₃, hR₃.cast (by simp only [List.append_nil, List.append_assoc]; rfl), ?_⟩
  obtain ⟨κ, hκ, old⟩ := data.jnValue true j
  obtain ⟨G, hG, hGr⟩ := E.columnPadVec_read divides twoPower
  have hsc : scD ≠ 0 := emptyDualScale_ne_zero _ _
  let c : ℂ := lam₃ * lam₂ * lam₁ * scD / G
  have hμ : c * E.K.complexEmbedding κ * (G * G) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hlam₃ hlam₂) hlam₁) hsc) hG)
      ((map_ne_zero _).mpr hκ)) (mul_ne_zero hG hG)
  refine (exists_field_const E.K.complexEmbedding
    (fun a : ℕ × List ℕ × List ℕ => a.1 < q ∧ Valid E.dim (freeStr divides twoPower E true 1) a.2.1 ∧
      Valid E.dim (freeStr divides twoPower E true (predGrade N (j.val + 1))) a.2.2)
    (fun a => sumOver E.dim (freeStr divides twoPower E true (j.val + 1)) (fun y =>
      St₃ (y ++ (a.2.1.reverse ++ a.2.2.reverse)) * freeVec divides twoPower E true (j.val + 1) a.1 y))
    (fun a => freeVec divides twoPower E true 1 a.1 a.2.1 *
      freeVec divides twoPower E true (predGrade N (j.val + 1)) a.1 a.2.2) _ hμ ?key).elim fun κ' hκH => ?fin
  case fin =>
    obtain ⟨hκ', H⟩ := hκH
    exact ⟨κ', hκ', fun x hx w y'' hw hy => H (x, w, y'') ⟨hx, hw, hy⟩⟩
  case key =>
    rintro ⟨x, w, y''⟩ ⟨hx, hw, hy⟩
    simp only
    change Valid E.dim (columnFreeWord D DL DR C divides twoPower 1) w at hw
    change Valid E.dim (columnFreeWord D DL DR C divides twoPower (predGrade N (j.val + 1))) y'' at hy
    let Ψ : Fin (E.dim (columnPadLetter D DL DR C).1) → Fin (E.dim (columnPadLetter D DL DR C).1) → ℂ := fun a b =>
      ∑ p : Fin (E.dim (columnPadLetter D DL DR C).1),
        sumOver E.dim (columnFreeWord D DL DR C divides twoPower (j.val + 1)) (fun y =>
          E.K.complexEmbedding (((data.packet (.inl (true, j))).stateEntry (data.state (.inl (true, j)))) (p.val :: (y
              ++ (w.reverse ++ a.val :: (y''.reverse ++ [b.val]))))) *
            (E.K.complexEmbedding (E.columnPadVec divides twoPower p.val) *
              E.K.complexEmbedding (E.columnVecFree divides twoPower (j.val + 1) x y)))
    have hΨ : ∀ a b, Ψ a b = E.K.complexEmbedding κ *
        (((G * E.columnPadRead a.val) * E.K.complexEmbedding (E.columnVecFree divides twoPower 1 x w)) *
          ((G * E.columnPadRead b.val) *
            E.K.complexEmbedding (E.columnVecFree divides twoPower (predGrade N (j.val + 1)) x y''))) := by
      intro a b
      have v1' : Valid E.dim (WordNode.dualWord (paddedWord D DL DR C (stringLabel C divides twoPower 1)))
          (a.val :: w) := by
        rw [columnWord_eq_free]; exact valid_cons a.isLt hw
      have vp' : Valid E.dim (WordNode.dualWord (paddedWord D DL DR C (stringLabel C divides twoPower
          (predGrade N (j.val + 1))))) (b.val :: y'') := by
        rw [columnWord_eq_free]; exact valid_cons b.isLt hy
      have o := congrArg E.K.complexEmbedding (old x hx (a.val :: w) (b.val :: y'')
        (by rw [hc]; exact v1') (by rw [hc]; exact vp'))
      rw [hc, hvt, columnWord_eq_free, map_sumOver] at o
      rw [E.columnVec_split divides twoPower 1 x w a.val v1',
        E.columnVec_split divides twoPower _ x y'' b.val vp'] at o
      simp only [map_mul, hGr _ (Fin.isLt _)] at o
      rw [← o]
      change _ = ∑ p : Fin (E.dim (columnPadLetter D DL DR C).1), sumOver E.dim _ (fun y => _)
      beta_reduce
      refine Finset.sum_congr rfl fun p _ => sumOver_congr E.dim _ fun y hy' => ?_
      rw [E.columnVec_split divides twoPower _ x y p.val (by
        rw [columnWord_eq_free]; exact valid_cons p.isLt hy')]
      simp only [map_mul, List.reverse_cons, List.cons_append, List.append_assoc, List.nil_append]
    have hn := E.columnPadRead_norm
    have pt : ∀ y, Valid E.dim (columnFreeWord D DL DR C divides twoPower (j.val + 1)) y →
        E.K.complexEmbedding (St₃ (y ++ (w.reverse ++ y''.reverse))) *
          E.K.complexEmbedding (E.columnVecFree divides twoPower (j.val + 1) x y) =
        ∑ b : Fin (E.dim (columnPadLetter D DL DR C).1), ∑ a : Fin (E.dim (columnPadLetter D DL DR C).1),
          (c * star (E.columnPadRead b.val) * star (E.columnPadRead a.val)) *
            ∑ p : Fin (E.dim (columnPadLetter D DL DR C).1),
              E.K.complexEmbedding (((data.packet (.inl (true, j))).stateEntry (data.state (.inl (true, j)))) (p.val
                  :: (y ++ (w.reverse ++ a.val :: (y''.reverse ++ [b.val]))))) *
                (E.K.complexEmbedding (E.columnPadVec divides twoPower p.val) *
                  E.K.complexEmbedding (E.columnVecFree divides twoPower (j.val + 1) x y)) := by
      intro y hy'
      have r₃ := rel₃ ((y ++ w.reverse) ++ y''.reverse) []
        (valid_app (valid_app hy' (valid_dualWord_reverse hw)) (valid_dualWord_reverse hy))
        List.Forall₂.nil
      simp only [List.append_nil, List.append_assoc] at r₃
      have r₂ : ∀ b : Fin (E.dim (columnPadLetter D DL DR C).1),
          E.K.complexEmbedding (St₂ (y ++ (w.reverse ++ (y''.reverse ++ [b.val])))) =
            lam₂ * ∑ a : Fin (E.dim (columnPadLetter D DL DR C).1), star (E.columnPadRead a.val) *
              E.K.complexEmbedding (St₁ (y ++ (w.reverse ++ a.val :: (y''.reverse ++ [b.val])))) := by
        intro b
        have h := rel₂ (y ++ w.reverse) (y''.reverse ++ [b.val]) (valid_app hy' (valid_dualWord_reverse hw))
          (valid_app (valid_dualWord_reverse hy) (valid_cons b.isLt List.Forall₂.nil))
        simp only [List.append_assoc] at h
        exact h
      have r₁ : ∀ a b : Fin (E.dim (columnPadLetter D DL DR C).1),
          E.K.complexEmbedding (St₁ (y ++ (w.reverse ++ a.val :: (y''.reverse ++ [b.val])))) =
            lam₁ * ∑ p : Fin (E.dim (columnPadLetter D DL DR C).1), (scD * E.columnPadRead p.val) *
              E.K.complexEmbedding (((data.packet (.inl (true, j))).stateEntry (data.state (.inl (true, j)))) (p.val
                  :: (y ++ (w.reverse ++ a.val :: (y''.reverse ++ [b.val]))))) := by
        intro a b
        have h := rel₁ [] (y ++ (w.reverse ++ a.val :: (y''.reverse ++ [b.val]))) List.Forall₂.nil (by
          have e : y ++ (w.reverse ++ a.val :: (y''.reverse ++ [b.val])) =
              y ++ ((w.reverse ++ [a.val]) ++ (y''.reverse ++ [b.val])) := by simp
          rw [e]
          exact valid_app hy' (valid_app
            (valid_app (valid_dualWord_reverse hw) (valid_cons a.isLt List.Forall₂.nil))
            (valid_app (valid_dualWord_reverse hy) (valid_cons b.isLt List.Forall₂.nil))))
        simp only [List.nil_append] at h
        exact h
      rw [r₃]
      simp only [r₂, r₁, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun p _ => ?_
      rw [hGr p.val p.isLt]
      simp only [c]
      field_simp
    calc E.K.complexEmbedding (sumOver E.dim (freeStr divides twoPower E true (j.val + 1)) (fun y =>
          St₃ (y ++ (w.reverse ++ y''.reverse)) * freeVec divides twoPower E true (j.val + 1) x y))
        = sumOver E.dim (columnFreeWord D DL DR C divides twoPower (j.val + 1)) (fun y =>
            ∑ b : Fin (E.dim (columnPadLetter D DL DR C).1), ∑ a : Fin (E.dim (columnPadLetter D DL DR C).1),
              (c * star (E.columnPadRead b.val) * star (E.columnPadRead a.val)) *
                ∑ p : Fin (E.dim (columnPadLetter D DL DR C).1),
                  E.K.complexEmbedding (((data.packet (.inl (true, j))).stateEntry (data.state (.inl (true, j))))
                      (p.val :: (y ++ (w.reverse ++ a.val :: (y''.reverse ++ [b.val]))))) *
                    (E.K.complexEmbedding (E.columnPadVec divides twoPower p.val) *
                      E.K.complexEmbedding (E.columnVecFree divides twoPower (j.val + 1) x y))) := by
          rw [map_sumOver]
          exact sumOver_congr _ _ fun y hy' => by rw [map_mul]; exact pt y hy'
      _ = ∑ b : Fin (E.dim (columnPadLetter D DL DR C).1), ∑ a : Fin (E.dim (columnPadLetter D DL DR C).1),
            (c * star (E.columnPadRead b.val) * star (E.columnPadRead a.val)) * Ψ a b := by
          rw [sumOver_finset_sum]
          refine Finset.sum_congr rfl fun b _ => ?_
          rw [sumOver_finset_sum]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [sumOver_mul_left, sumOver_finset_sum]
      _ = ∑ b : Fin (E.dim (columnPadLetter D DL DR C).1), ∑ a : Fin (E.dim (columnPadLetter D DL DR C).1),
            (c * E.K.complexEmbedding κ * (G * G) *
              (E.K.complexEmbedding (E.columnVecFree divides twoPower 1 x w) *
                E.K.complexEmbedding (E.columnVecFree divides twoPower (predGrade N (j.val + 1)) x y''))) *
              (star (E.columnPadRead b.val) * E.columnPadRead b.val) * (star (E.columnPadRead a.val) * E.columnPadRead
                  a.val) := by
          refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => ?_
          rw [hΨ]
          ring
      _ = _ := by
          rw [Finset.sum_congr rfl fun b _ => (Finset.mul_sum _ _ _).symm, ← Finset.sum_mul, ← Finset.mul_sum]
          rw [hn]
          simp only [freeVec, map_mul]
          ring

/-! ### The new seed data -/

theorem freeStr_old (s : Bool) (j : ℕ) : ∀ a ∈ freeStr divides twoPower E s j, a.1 ∈ E.oldLetters := by
  cases s
  · exact rowFree_old divides twoPower j
  · exact columnFree_old divides twoPower j

theorem freeWord_old (c : SeedCat D N) : ∀ a ∈ freeWord divides twoPower E data c, a.1 ∈ E.oldLetters := by
  rcases c with ⟨s, j⟩ | ⟨⟨s, m⟩⟩ | ⟨⟩
  · exact old_append (freeStr_old divides twoPower s _)
      (old_append (old_dualWord (freeStr_old divides twoPower s 1)) (old_dualWord (freeStr_old divides twoPower s _)))
  · exact old_append (old_dualWord (freeStr_old divides twoPower s _)) (dd_old data s m)
  · exact old_append (freeStr_old divides twoPower true 1) (freeStr_old divides twoPower false 1)

/-- The identity of each state of the new seed data. -/
def StateLaw (c : SeedCat D N) (St : List ℕ → E.K.K) : Prop :=
  match c with
  | .inl (s, j) => JnLaw divides twoPower E s j St
  | .inr (.inl ⟨s, m⟩) => VxLaw divides twoPower E data s m St
  | .inr (.inr ()) => EdgeLaw divides twoPower E data St

theorem exists_state (hs : ∀ j, data.str false j = rowStringWord D DL DR C divides twoPower j)
    (hc : ∀ j, data.str true j =
      WordNode.dualWord (paddedWord D DL DR C (stringLabel C divides twoPower j)))
    (hvf : data.vec false = E.rowStringVec divides twoPower) (hvt : data.vec true = E.columnVec divides twoPower)
    (c : SeedCat D N) :
    ∃ St, EvenTableLetters.Realized E (freeWord divides twoPower E data c) St ∧
      StateLaw divides twoPower data c St := by
  rcases c with ⟨s, j⟩ | ⟨⟨s, m⟩⟩ | ⟨⟩
  · cases s
    · exact jn_rows divides twoPower data hs hvf j
    · exact jn_cols divides twoPower data hc hvt j
  · cases s
    · exact vx_rows divides twoPower data hs hvf m
    · exact vx_cols divides twoPower data hc hvt m
  · exact edge_law divides twoPower data hs hc hvf hvt data.N_pos

/-- **Seed data without the closing pads**: seed data whose strings are the stored row strings and the duals of the
padded carries, with their vectors, give seed data with the same grades, gauges and decoders whose strings are
`rowFreeWord` (`2j` letters) and `columnFreeWord` (two letters). -/
theorem exists_entranceSeedData_padFree
    (hs : ∀ j, data.str false j = rowStringWord D DL DR C divides twoPower j)
    (hc : ∀ j, data.str true j =
      WordNode.dualWord (paddedWord D DL DR C (stringLabel C divides twoPower j)))
    (hvf : data.vec false = E.rowStringVec divides twoPower) (hvt : data.vec true = E.columnVec divides twoPower) :
    ∃ data' : EntranceSeedData E N, data'.str = freeStr divides twoPower E ∧ data'.dd = data.dd := by
  choose St hR hL using exists_state divides twoPower data hs hc hvf hvt
  choose Y v σ hY using hR
  refine ⟨{
    N_pos := data.N_pos
    str := freeStr divides twoPower E
    strOld := freeStr_old divides twoPower
    strBased := fun s j h1 hN => by
      cases s
      · exact rowFree_based divides twoPower data hs j h1 hN
      · exact columnFree_based divides twoPower data hc j h1 hN
    vec := freeVec divides twoPower E
    matched := fun s j _ _ i k hi hk y' hv => by
      cases s
      · have h := E.rowVecFree_matched divides twoPower j ⟨i, hi⟩ ⟨k, hk⟩ y' hv
        simp only [Fin.mk.injEq] at h
        exact h
      · have h := E.columnVecFree_matched divides twoPower j ⟨i, hi⟩ ⟨k, hk⟩ y' hv
        simp only [Fin.mk.injEq] at h
        exact h
    gauge := data.gauge
    gauge_pow := data.gauge_pow
    dd := data.dd
    zBased := data.zBased
    ddWord := data.ddWord
    own := data.own
    oppR := data.oppR
    oppL := data.oppL
    placed := data.placed
    word := freeWord divides twoPower E data
    old := freeWord_old divides twoPower data
    packet := Y
    vector := v
    state := σ
    jnWord := fun _ _ => rfl
    vxWord := fun _ _ => rfl
    edgeWord := rfl
    jnValue := fun s j => by
      rw [hY]
      exact hL (.inl (s, j))
    vxValue := fun s m => by
      rw [hY]
      exact hL (.inr (.inl ⟨s, m⟩))
    edgeValue := by
      rw [hY]
      exact hL (.inr (.inr ())) }, rfl, rfl⟩

theorem freeStr_length (s : Bool) (j : ℕ) (h1 : 1 ≤ j) : (freeStr divides twoPower E s j).length ≤ 2 * j := by
  cases s
  · exact (rowFreeWord_length D DL DR C divides twoPower j).le
  · change (columnFreeWord D DL DR C divides twoPower j).length ≤ 2 * j
    rw [columnFreeWord_length]
    omega

end SymPlGH.Decision.Even.Exist
