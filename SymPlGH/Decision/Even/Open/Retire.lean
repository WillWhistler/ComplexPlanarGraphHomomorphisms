module

public import SymPlGH.Decision.Even.Open.BlockCols
public import SymPlGH.Decision.Even.Open.OldColumns
public import SymPlGH.Decision.Even.CertUZero

@[expose] public section

attribute [local simp] Function.swap

/-!
# Retirement of unmarked root trees

Theorem 42.1 (the spans are taken over the trees, multiplicities and endpoint choices, retaining the
physical colours as indices, and `U_i = 0` is required for `i ≠ 0`. Thus every unmarked tree is
allowed at every cut), and
for separate regions each `b^*` uses only name zero. The state `S` of an unmarked root tree is a row on the
assignments of its interval, and the interval decomposition resolves the identity: `S = Σ_b (S row_bᵀ) col_bᵀ`. The
reading `S row_bᵀ` of the tree at a summand of name `R_i` is the contraction of the piece tensor of the root with a
fill state of type `(slots, i)`, which lies in the span of the lists (the closure of Theorem 42.1); for `i ≠ 0` it
vanishes
by the test `U_i = 0` (`rootTree_read_zero`). Hence `S` is a combination of the columns of name `R₀`, and these are
readings of generated states when the columns are generated (`rootTree_state_generated`); they are, when the block maps
are (`rootTree_closedState`, `rootTree_closedState_of_moreV`).
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Even.Open

open CategoryTheory MonoidalCategory SymPlGH.Decision.Compile SymPlGH.Decision.Compile.Bal
open SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Words
open SymPlGH.Decision.Even.Cert (EvenLayout evenAug)
open Matrix

section Flat

variable {ι : Type} {Hc : ι → Type} [∀ i, Fintype (Hc i)] [∀ i, DecidableEq (Hc i)]
  {A : PieceAlphabet ℂ Hc} (Q : Cert.AlphaNum A) (mk : A.Kind) {FL : JType A → List FM}

/-- **A vector of the span of the lists at a reached type is stored by a flat matrix of the flat span.** -/
theorem exists_flat_of_span {t : JType A} {v : JSpace (K := ℂ) A mk t}
    (hv : v ∈ Submodule.span ℂ (Cert.listsOf Q mk FL t)) (hR : Cert.Reach A t) :
    ∃ F ∈ Cert.FSpan (FL t), Cert.St Q mk t v F := by
  induction hv using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨F, hF, hst⟩ := hx hR
    exact ⟨F, Submodule.subset_span hF, hst⟩
  | zero => exact ⟨0, Submodule.zero_mem _, Cert.St.zero Q mk⟩
  | add x y _ _ hx hy =>
    obtain ⟨F, hF, sx⟩ := hx
    obtain ⟨G, hG, sy⟩ := hy
    exact ⟨F + G, Submodule.add_mem _ hF hG, Cert.St.add Q mk sx sy⟩
  | smul c x _ hx =>
    obtain ⟨F, hF, sx⟩ := hx
    exact ⟨c • F, Submodule.smul_mem _ c hF, Cert.St.smul Q mk c sx⟩

end Flat

section TreeColumns

variable {s : Shape} {A : ℕ → FM} (M : Model s A) (Dt : M.WData) (h : EvenFlat M.r M.R M.D)
  (hP : Dt.P.Unitary M.d) (hE : Dt.E.Isometric M.d) (lay : EvenLayout) [IsEmpty s.Sym] (ht : Cert.TrivFlat M.r)
  (hB : Cert.BlocksGenerated Dt)
include ht hB

/-- **The interval columns of every tree of layout pieces are generated** (for Theorem 42.1) when
the block maps are, the old
letters read as their one-letter words. -/
theorem treeColumns_of_blocks {l : Option (Cert.alphaOf M Dt h hP hE lay).Kind}
    (t : PieceTree (Cert.alphaOf M Dt h hP hE lay) l) :
    ColumnsGenerated M.r Dt.G (t.dec (Cert.namesOf M Dt h hP hE)) (t.bw fun o => wordOf (Λ := s.Sym) (some o))
      (t.benc h (fun o => wordOf (Λ := s.Sym) (some o)) (fun _ => Equiv.refl _)) :=
  PieceTree.columnsGenerated h Dt.P Dt.E hP hE _ _ (namesGenerated_of_blocks h hP hE ht hB)
    (oldColumns_of_blocks h hP hE ht hB) t

/-- **The columns of the interval before the mark of every marked tree are generated** (for Theorem 42.1) when the block
maps are. -/
theorem markedColumnsB_of_blocks {mk : (Cert.alphaOf M Dt h hP hE lay).Kind}
    {l : Option (Cert.alphaOf M Dt h hP hE lay).Kind} (t : MTree (Cert.alphaOf M Dt h hP hE lay) mk l) :
    ColumnsGenerated M.r Dt.G (t.Db (Cert.namesOf M Dt h hP hE)) (t.bwB fun o => wordOf (Λ := s.Sym) (some o))
      (t.encB h (fun o => wordOf (Λ := s.Sym) (some o)) (fun _ => Equiv.refl _)) :=
  MTree.columnsGeneratedB h Dt.P Dt.E hP hE _ _ (namesGenerated_of_blocks h hP hE ht hB)
    (oldColumns_of_blocks h hP hE ht hB) t

/-- **The columns of the interval after the mark of every marked tree are generated** (for Theorem 42.1) when the block
maps are. -/
theorem markedColumnsA_of_blocks {mk : (Cert.alphaOf M Dt h hP hE lay).Kind}
    {l : Option (Cert.alphaOf M Dt h hP hE lay).Kind} (t : MTree (Cert.alphaOf M Dt h hP hE lay) mk l) :
    ColumnsGenerated M.r Dt.G (t.Da (Cert.namesOf M Dt h hP hE)) (t.bwA fun o => wordOf (Λ := s.Sym) (some o))
      (t.encA h (fun o => wordOf (Λ := s.Sym) (some o)) (fun _ => Equiv.refl _)) :=
  MTree.columnsGeneratedA h Dt.P Dt.E hP hE _ _ (namesGenerated_of_blocks h hP hE ht hB)
    (oldColumns_of_blocks h hP hE ht hB) t

end TreeColumns

section Retire

variable {s : Shape} {lay : EvenLayout} {A : ℕ → FM} (M : Model (evenAug s lay) A) (Dt : M.WData)
  (h : EvenFlat M.r M.R M.D) (hP : Dt.P.Unitary M.d) (hE : Dt.E.Isometric M.d)
  (hok : Cert.LayOK s lay) (hD : Dt.Matches) (hS : M.SlotsRead) (ht : Cert.TrivFlat M.r)
  (hEx : (evenAug s lay).Extra A)
  (hz : ∀ e ∈ Cert.uzeroIds s lay, Cert.PairAt ((evenAug s lay).mat A) (evenAug s lay).rows (evenAug s lay).cols e)
include hok hD hS ht hEx hz

/-- **An unmarked root tree reads only at the unit name** (Theorem 42.1, `U_i = 0`): at every summand of its interval
decomposition with a name other than `R₀`, the reading of the tree vanishes. The reading is the contraction of the
root tensor with a fill state, which lies in the span of the lists; the test kills it. -/
theorem rootTree_read_zero {l : Option (Cert.alphaOf M Dt h hP hE lay).Kind}
    (t : PieceTree (Cert.alphaOf M Dt h hP hE lay) l) (hl : l = none)
    (b : (t.dec (Cert.namesOf M Dt h hP hE)).β) (hb : (t.dec (Cert.namesOf M Dt h hP hE)).name b ≠ none) :
    t.state (Cert.tensorOf M Dt h hP hE lay) * ((t.dec (Cert.namesOf M Dt h hP hE)).row b)ᵀ = 0 := by
  cases t with
  | node π f =>
    have hb' : (f.dec (Cert.namesOf M Dt h hP hE)).name b ≠ none := hb
    obtain ⟨r, hr⟩ := Option.ne_none_iff_exists'.mp hb'
    have hv := fill_comp_mem_joint (mk := Cert.mkOf M Dt h hP hE hok) (Cert.tensorOf M Dt h hP hE lay)
      (Cert.namesOf M Dt h hP hE) f b
    have hspan := closure_le_span_of_lists (Cert.listsOf (Cert.numOf M Dt h hP hE lay) (Cert.mkOf M Dt h hP hE hok)
      (Cert.flatL M Dt h hP hE)) (Cert.hL_of_flatClosure (Cert.flatClosureOf M Dt h hP hE hok hD hS ht hEx)) _ hv
    obtain ⟨F, hF, hst⟩ := exists_flat_of_span _ _ hspan (Cert.FillReach.sig π)
    have hnode := Cert.st_node (Cert.numOf M Dt h hP hE lay) (Cert.mkOf M Dt h hP hE hok)
      (Cert.tensorOf M Dt h hP hE lay) π _ hst ((Cert.flatClosureOf M Dt h hP hE hok hD hS ht hEx).hT π)
    have hF' : F ∈ Cert.FSpan (Cert.flatL M Dt h hP hE
        (.inl (.inr ((Cert.alphaOf M Dt h hP hE lay).sig π, some r)))) := by
      rw [← hr]; exact hF
    have hzero := Cert.rootReading_span_zero M Dt h hP hE hok hz π hl r F hF'
    have hzero' : fmul ((Cert.numOf M Dt h hP hE lay).hn ((f.dec (Cert.namesOf M Dt h hP hE)).name b)).n
        ((Cert.numOf M Dt h hP hE lay).sig ((Cert.alphaOf M Dt h hP hE lay).sig π)).n
        ((Cert.numOf M Dt h hP hE lay).po ((Cert.alphaOf M Dt h hP hE lay).parent π)).n F
        ((Cert.flatClosureOf M Dt h hP hE hok hD hS ht hEx).TF π) = 0 := by
      rw [hr]; exact hzero
    rw [hzero'] at hnode
    have h0 := Cert.St.unique _ _ hnode (Cert.St.zero _ _)
    show Cert.tensorOf M Dt h hP hE lay π * f.mat (Cert.tensorOf M Dt h hP hE lay) *
      ((f.dec (Cert.namesOf M Dt h hP hE)).row b)ᵀ = 0
    rw [Matrix.mul_assoc]
    exact h0

/-- **The state of an unmarked root tree is the reading of a generated state** (Theorem 42.1 and Lemma 14.22,
retirement): if the
columns of its interval decomposition are readings of generated maps through an enumeration `e` of the assignments of
a word `W`, then the state of the tree is the reading through `e` of a generated map from the unit to `W`: the
combination of the columns of name `R₀` with the readings of the tree at them. -/
theorem rootTree_state_generated (t : PieceTree (Cert.alphaOf M Dt h hP hE lay) none)
    {W : Word ((evenAug s lay).Sym ⊕ (evenAug s lay).Rem)} (e : t.Y ≃ Fin (M.r.osz (real (gl M.R M.D) W)))
    (hc : ColumnsGenerated M.r Dt.G (t.dec (Cert.namesOf M Dt h hP hE)) W e) :
    ∃ g : real (gl M.R M.D) (.empty : Word ((evenAug s lay).Sym ⊕ (evenAug s lay).Rem)) ⟶ real (gl M.R M.D) W,
      Generated M.d Dt.G g ∧ ∀ u y, t.state (Cert.tensorOf M Dt h hP hE lay) u y = M.r.read g (e y) 0 := by
  classical
  choose c gc hcol using hc
  -- the columns of name `R₀` as generated states
  have hq : ∀ b, ∃ q : real (gl M.R M.D) (.empty : Word ((evenAug s lay).Sym ⊕ (evenAug s lay).Rem)) ⟶
      real (gl M.R M.D) W, Generated M.d Dt.G q ∧
        ((t.dec (Cert.namesOf M Dt h hP hE)).name b = none → M.r.read q = M.r.read (c b)) := by
    intro b
    by_cases h0 : (t.dec (Cert.namesOf M Dt h hP hE)).name b = none
    · obtain ⟨q, gq, rq⟩ := bc_gen_cast_src (congrArg (wordOf (Λ := (evenAug s lay).Sym)) h0) (c b) (gc b)
      exact ⟨q, gq, fun _ => rq⟩
    · exact ⟨0, Generated.zero, fun h1 => absurd h1 h0⟩
  choose q gq rq using hq
  let u₀ : (Cert.alphaOf M Dt h hP hE lay).PO none := ()
  refine ⟨∑ b, ∑ x, (t.state (Cert.tensorOf M Dt h hP hE lay) *
    ((t.dec (Cert.namesOf M Dt h hP hE)).row b)ᵀ) u₀ x • q b, ?_, fun u y => ?_⟩
  · refine Finset.sum_induction _ (Generated M.d Dt.G) (fun _ _ => Generated.add) Generated.zero fun b _ => ?_
    exact Finset.sum_induction _ (Generated M.d Dt.G) (fun _ _ => Generated.add) Generated.zero
      fun x _ => Generated.smul _ (gq b)
  · have hu : u = u₀ := rfl
    subst hu
    -- the resolution of the identity by the interval decomposition
    have hres : ∑ b, ((t.dec (Cert.namesOf M Dt h hP hE)).row b)ᵀ * ((t.dec (Cert.namesOf M Dt h hP hE)).col b)ᵀ =
        1 := by
      have := congrArg Matrix.transpose (t.dec (Cert.namesOf M Dt h hP hE)).resolve
      simpa only [Matrix.transpose_sum, Matrix.transpose_mul, Matrix.transpose_one] using this
    have hSum : t.state (Cert.tensorOf M Dt h hP hE lay) = ∑ b, (t.state (Cert.tensorOf M Dt h hP hE lay) *
        ((t.dec (Cert.namesOf M Dt h hP hE)).row b)ᵀ) * ((t.dec (Cert.namesOf M Dt h hP hE)).col b)ᵀ := by
      conv_lhs => rw [← Matrix.mul_one (t.state (Cert.tensorOf M Dt h hP hE lay)), ← hres]
      rw [Matrix.mul_sum]
      simp only [Matrix.mul_assoc]
    conv_lhs => rw [hSum]
    rw [Matrix.sum_apply, map_sum, Finset.sum_apply, Finset.sum_apply]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Matrix.mul_apply, map_sum, Finset.sum_apply, Finset.sum_apply]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [map_smul, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, Matrix.transpose_apply]
    by_cases h0 : (t.dec (Cert.namesOf M Dt h hP hE)).name b = none
    · have h1 : M.r.osz (real (gl M.R M.D) (wordOf (Λ := (evenAug s lay).Sym)
          ((t.dec (Cert.namesOf M Dt h hP hE)).name b))) = 1 := by
        rw [h0]; exact Cert.osz_unit' ht
      have hx0 : (x : ℕ) = 0 := by have := x.isLt; omega
      rw [hcol b y x, rq b h0]
      congr 1
      show M.r.read (c b) (e y) x = M.r.read (c b) (e y) 0
      rw [hx0]
    · rw [rootTree_read_zero M Dt h hP hE hok hD hS ht hEx hz t rfl b h0]
      simp

/-- **Retirement** (Theorem 42.1 and Lemma 14.22: `U_i = 0` is required for `i ≠ 0`, so every unmarked tree is
allowed at every cut): at a model of a certificate without symmetric letters whose block maps are generated,
the state of every unmarked root tree of layout pieces is the reading of a generated map from the unit to the
word of its interval (the old letters read as their one-letter words). -/
theorem rootTree_closedState (hB : Cert.BlocksGenerated Dt) (t : PieceTree (Cert.alphaOf M Dt h hP hE lay) none) :
    ∃ g : real (gl M.R M.D) (.empty : Word ((evenAug s lay).Sym ⊕ (evenAug s lay).Rem)) ⟶
      real (gl M.R M.D) (t.bw fun o => wordOf (Λ := (evenAug s lay).Sym) (some o)),
      Generated M.d Dt.G g ∧ ∀ u y, t.state (Cert.tensorOf M Dt h hP hE lay) u y =
        M.r.read g (t.benc h (fun o => wordOf (Λ := (evenAug s lay).Sym) (some o)) (fun _ => Equiv.refl _) y) 0 := by
  have := isEmpty_sym (lay := lay) hok.nsym
  exact rootTree_state_generated M Dt h hP hE hok hD hS ht hEx hz t _
    (treeColumns_of_blocks M Dt h hP hE lay ht hB t)

end Retire

section Glue

open SymPlGH.Decision.Run SymPlGH.Decision.Branch

/-- The check of the block maps reads the same data in the augmented shape. -/
theorem blocksGenB_evenAug (s : Shape) (lay : EvenLayout) : Cert.blocksGenB (evenAug s lay) = Cert.blocksGenB s := by
  simp only [Cert.blocksGenB, Cert.evenAug_nrem, Cert.evenAug_eblk, Cert.evenAug_catGens]

/-- **Retirement at a passing certificate** (for Theorem 42.1), in the slot model of a true sentence: from the checks of
`moreV` (`evenValid`), the further identities of the augmented shape and the passing data of the model, the state of
every unmarked root tree of layout pieces is the reading of a generated map from the unit to the word of its
interval. -/
theorem rootTree_closedState_of_moreV {c : SheetCode} {cc : Option CycCode} {s : Shape} {A : ℕ → FM}
    (hv : Cert.evenValid Cert.moreV c cc s = true) (hex : (evenAug s (Cert.layOf s)).Extra A)
    (ha : (evenAug s (Cert.layOf s)).ActionChecks A) (hD : (Shape.slotModel ha).slotDt.Matches)
    (hl : (Shape.slotModel ha).ListedChecksAt (Shape.slotModel ha).slotDt)
    (hs : ScalarRef (evenAug s (Cert.layOf s)) A) (hok : Cert.LayOK s (Cert.layOf s))
    (t : PieceTree (Cert.alphaOf (Shape.slotModel ha) (Shape.slotModel ha).slotDt
      (Shape.slotModel_evenFlat ha hs hok.nsym) hl.unitary hl.isometric (Cert.layOf s)) none) :
    ∃ g : real (gl (Shape.slotModel ha).R (Shape.slotModel ha).D)
        (.empty : Word ((evenAug s (Cert.layOf s)).Sym ⊕ (evenAug s (Cert.layOf s)).Rem)) ⟶
      real (gl (Shape.slotModel ha).R (Shape.slotModel ha).D)
        (t.bw fun o => wordOf (Λ := (evenAug s (Cert.layOf s)).Sym) (some o)),
      Generated (Shape.slotModel ha).d (Shape.slotModel ha).slotDt.G g ∧
      ∀ u y, t.state (Cert.tensorOf (Shape.slotModel ha) (Shape.slotModel ha).slotDt
          (Shape.slotModel_evenFlat ha hs hok.nsym) hl.unitary hl.isometric (Cert.layOf s)) u y =
        (Shape.slotModel ha).r.read g (t.benc (Shape.slotModel_evenFlat ha hs hok.nsym)
          (fun o => wordOf (Λ := (evenAug s (Cert.layOf s)).Sym) (some o)) (fun _ => Equiv.refl _) y) 0 :=
  rootTree_closedState (Shape.slotModel ha) (Shape.slotModel ha).slotDt (Shape.slotModel_evenFlat ha hs hok.nsym)
    hl.unitary hl.isometric hok hD hl.slots (Shape.slotModel_trivFlat ha hs hok.nsym) hex
    (Cert.uzeroIds_of_moreV hv hex)
    (Cert.blocksGenerated_of (s := evenAug s (Cert.layOf s)) (M := Shape.slotModel ha) hok.nsym hD
      ((blocksGenB_evenAug s (Cert.layOf s)).trans
        (Cert.blocksGenB_of_moreT (Cert.evenValid_moreT_of_moreU (Cert.evenValid_moreU_of_moreV hv)) hex))) t

end Glue

end SymPlGH.Decision.Even.Open
