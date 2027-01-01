module

public import SymPlGH.Decision.Compile.Bal.Graded.BrFacts
public import SymPlGH.Decision.Spaces.Graded.GInputs

/-!
# The bridges and the input letters from their listed checks

Section 44 (a partition of `1_K` into nonzero orthogonal central projections `e_i`,
grouped into components, with a bimodule isometry `a_i : e_i K → D_i D'_i`; the embeddings of
the input objects into sums of mixed words, checking the projections).

* The bridges (`mkBridges : Bridges M.d M.R M.D`): the maps `a_i` with the listed matrices; the identities
  of `brgIds` give orthogonality (an identity `x + x = x` says that `x` vanishes, `eq_zero_of_zeroId`), the sum
  and the supports.
* The input letters (`mkInputs : GradedInputs Dt.G gc`): for every answer entry the input letter of the
  shape, the listed presentation of `A_Z`, the string of the label exponents, the embedding `e_Z` with the
  listed matrix and its positive scalar, and the admissible range projection from the witnessed membership of
  the bent range projection, transported to the presentation of the strand (`flatPv_sim`). They are read by the
  answer entries (`GradRd.InRd.ofBrAll`).
-/

@[expose] public section

noncomputable section

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Compile.Bal.Graded

open CategoryTheory MonoidalCategory SymPlGH.Decision.Compile SymPlGH.Decision.Compile.Bal
open SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Words SymPlGH.Decision.Spaces.Graded FactorsC PObj

variable {s : Shape} {A : ℕ → FM} {M : Model s A} {Dt : M.WData} {g : GPart}

local notation "Rd" => Reads M.r (s.mat A) s.rows s.cols
local notation "VV" => ltabOf s g

section Bridges

variable (E : BrEnv M Dt g)
include E

/-- The left part of a factored bridge map is read by its listed form. -/
theorem rd_eLeft {b : BrgC} {X : M.C} (gX : GoodOb M.r (nO s g) X) {l : List ℕ} (hl : M.r.ol X = l)
    {I : M.C} {e : 𝟙_ M.C ⟶ I} {e' : I ⟶ 𝟙_ M.C}
    (he : Rd (brgE b) (e ≫ e')) :
    Rd (eLeft VV b l) ((λ_ X).inv ≫ (e ≫ e') ▷ X ≫ (λ_ X).hom) :=
  GradRd.rd_eLeft E.hV gX hl he

/-- The right part of a factored bridge map is read by its listed form. -/
theorem rd_eRight {b : BrgC} {X : M.C} (gX : GoodOb M.r (nO s g) X) {l : List ℕ} (hl : M.r.ol X = l)
    {I : M.C} {e : 𝟙_ M.C ⟶ I} {e' : I ⟶ 𝟙_ M.C}
    (he : Rd (brgE b) (e ≫ e')) :
    Rd (eRight VV b l) ((ρ_ X).inv ≫ X ◁ (e ≫ e') ≫ (ρ_ X).hom) :=
  GradRd.rd_eRight E.hV gX hl he

end Bridges

/-- A sum of forms reading maps between the same objects reads the sum. -/
theorem Reads.sumT {k : ℕ} (hk : 0 < k) {X Y : M.C} {t : ℕ → TM} {φ : ℕ → (X ⟶ Y)}
    (h : ∀ i < k, Rd (t i) (φ i)) {lX lY : List ℕ} (hX : M.r.ol X = lX) (hY : M.r.ol Y = lY) :
    Rd (lX, lY, sumTerms ((List.range k).map fun i => (t i).2.2)) (∑ i ∈ Finset.range k, φ i) :=
  GradRd.Reads.sumT hk h hX hY

/-- Mapping over a list is mapping over the range of its length with the entries read by index. -/
theorem map_eq_range {β γ : Type} [Inhabited β] (l : List β) (f : β → γ) :
    l.map f = (List.range l.length).map fun i => f (l.getD i default) := by
  apply List.ext_getElem (by simp)
  intro i h1 h2
  have h : i < l.length := by simpa using h1
  simp [List.getElem?_eq_getElem h]

/-- The entry of an index. -/
abbrev bE {g : GPart} (i : Fin g.brg.length) : BrgC := g.brg.get i

/-- The `i`-th bridge entry lies in the bridge list. -/
theorem bE_mem {g : GPart} (i : Fin g.brg.length) : bE i ∈ g.brg := List.get_mem _ _

/-- The `i`-th bridge entry is the entry at position `i` of the bridge list. -/
theorem bE_getD {g : GPart} (i : Fin g.brg.length) : g.brg.getD i.val default = bE i := by
  rw [List.getD_eq_getElem _ _ i.isLt]; rfl

section Bridges

variable (E : BrEnv M Dt g) (hne : g.brg ≠ []) (hC : brgComb (nO s g) g.brg = true)
  (hI : ∀ e ∈ brgIds (ltabOf s g) g.brg, IdHolds (s.mat A) s.rows s.cols e)
include E hC hI

/-- Every listed bridge has an index within the list, matching its position, and object codes
    within range. -/
theorem brg_codes {b : BrgC} (hb : b ∈ g.brg) :
    b.2.1 < g.brg.length ∧ (g.brg.getD b.2.1 default).2.1 = b.2.1 ∧ b.2.2.1.1 ≤ nO s g ∧ b.2.2.1.2 ≤ nO s g := by
  unfold brgComb at hC
  simp only [List.all_eq_true, decide_eq_true_eq] at hC
  exact hC b hb

/-- The identities of the first bridge check hold at the stored matrices. -/
theorem brg_first {b : BrgC} (hb : b ∈ g.brg) {e : List MTok × List MTok}
    (he : e ∈ rdIds (ltabOf s g) [0] [b.2.2.1.1, b.2.2.1.2] b.2.2.2 ++
      [teq (eLeft (ltabOf s g) b [b.2.2.1.1]) ((ltabOf s g).tid [b.2.2.1.1]),
        teq (eRight (ltabOf s g) b [b.2.2.1.2]) ((ltabOf s g).tid [b.2.2.1.2])]) :
    IdHolds (s.mat A) s.rows s.cols e :=
  hI e (by unfold brgIds; simp only [List.mem_append]; exact Or.inl (Or.inl (List.mem_flatMap.2 ⟨b, hb, he⟩)))

/-- The orthogonality identities of two different bridges hold at the stored matrices. -/
theorem brg_second {i j : ℕ} (hi : i < g.brg.length) (hj : j < g.brg.length) {e : List MTok × List MTok}
    (he : e ∈ if i = j then [] else [zeroId (tcomp (brgE (g.brg.getD i default)) (brgE (g.brg.getD j default)))]) :
    IdHolds (s.mat A) s.rows s.cols e :=
  hI e (by
    unfold brgIds; simp only [List.mem_append]
    exact Or.inl (Or.inr (List.mem_flatMap.2 ⟨i, List.mem_range.2 hi,
      List.mem_flatMap.2 ⟨j, List.mem_range.2 hj, he⟩⟩)))

/-- The source object of every bridge is good. -/
theorem good_D (i : Fin g.brg.length) : GoodOb M.r (nO s g) (obC M (bE i).2.2.1.1) :=
  GoodOb.of_ol (ol_obC M _) (by simp) (by simpa using (brg_codes E hC hI (bE_mem i)).2.2.1)

/-- The target object of every bridge is good. -/
theorem good_D' (i : Fin g.brg.length) : GoodOb M.r (nO s g) (obC M (bE i).2.2.1.2) :=
  GoodOb.of_ol (ol_obC M _) (by simp) (by simpa using (brg_codes E hC hI (bE_mem i)).2.2.2)

/-- The isometry `a_i` of an index: the map with the listed matrix. -/
def brgMap (i : Fin g.brg.length) : 𝟙_ M.C ⟶ obC M (bE i).2.2.1.1 ⊗ obC M (bE i).2.2.1.2 :=
  slotMap M _ _ (bE i).2.2.2

/-- The map of every bridge is read by its listed form `brgA`. -/
theorem rd_brgA (i : Fin g.brg.length) : Rd (brgA (bE i)) (brgMap (M := M) i) :=
  rd_slotMap' E (GoodOb.unit E.hV.unit) ((good_D E hC hI i).tensor (good_D' E hC hI i)) (ol_unit_zero E.hV)
    (by rw [M.r.ol_tensor, ol_obC, ol_obC]; rfl)
    (fun e he => brg_first E hC hI (bE_mem i) (List.mem_append_left _ he))

/-- The idempotent of every bridge is read by its listed form `brgE`. -/
theorem rd_brgE (i : Fin g.brg.length) :
    Rd (brgE (bE i)) (brgMap (M := M) i ≫ M.d.adjoint (brgMap (M := M) i)) :=
  GradRd.rd_brgE_of (rd_brgA E hC hI i)

include hne in
/-- **The bridges of Section 44** from the listed checks. -/
def mkBridges : Bridges M.d M.R M.D where
  I := Fin g.brg.length
  fin := inferInstance
  o i := ⟨(bE i).2.1, (brg_codes E hC hI (bE_mem i)).1⟩
  o_o i := by
    apply Fin.ext
    show (g.brg.get ⟨(bE i).2.1, _⟩).2.1 = (bE i).2.1
    have h := (brg_codes E hC hI (bE_mem i)).2.1
    rwa [List.getD_eq_getElem _ _ (brg_codes E hC hI (bE_mem i)).1] at h
  Db i := obC M (bE i).2.2.1.1
  Db' i := obC M (bE i).2.2.1.2
  a i := brgMap i
  e_orth i j hij := by
    have hij' : i.val ≠ j.val := fun h => hij (Fin.ext h)
    have h := brg_second E hC hI i.isLt j.isLt (by rw [ite_of_not hij']; exact List.mem_singleton_self _)
    rw [bE_getD, bE_getD] at h
    exact eq_zero_of_zeroId (Reads.tcomp (rd_brgE E hC hI i) (rd_brgE E hC hI j)) h
  e_sum := by
    have hk : 0 < g.brg.length := List.length_pos_iff.2 hne
    have h := hI _ (by unfold brgIds; simp only [List.mem_append]; exact Or.inr (List.mem_singleton_self _))
    rw [map_eq_range] at h
    have hs := Reads.sumT (M := M) (t := fun i => brgE (g.brg.getD i default))
      (φ := fun i => if hi : i < g.brg.length then brgMap ⟨i, hi⟩ ≫ M.d.adjoint (brgMap ⟨i, hi⟩) else 0) hk
      (fun i hi => by
        simp only [hi, dite_true]
        rw [show g.brg.getD i default = bE ⟨i, hi⟩ from bE_getD ⟨i, hi⟩]
        exact rd_brgE E hC hI ⟨i, hi⟩) (ol_unit_zero E.hV) (ol_unit_zero E.hV)
    have hu := Reads.tid' E.hV (GoodOb.unit (N := nO s g) E.hV.unit) (ol_unit_zero E.hV)
    have heq := Reads.eq_of_extra hs hu h
    rw [← heq, ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [i.isLt, dite_true]
  Db_left i := by
    have hD := ol_obC M (bE i).2.2.1.1
    have h := brg_first E hC hI (bE_mem i) (List.mem_append_right _ (List.mem_cons_self ..))
    exact Reads.eq_of_extra (rd_eLeft E (good_D E hC hI i) hD (rd_brgE E hC hI i))
      (Reads.tid' E.hV (good_D E hC hI i) hD) h
  Db'_right i := by
    have hD := ol_obC M (bE i).2.2.1.2
    have h := brg_first E hC hI (bE_mem i) (List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
    exact Reads.eq_of_extra (rd_eRight E (good_D' E hC hI i) hD (rd_brgE E hC hI i))
      (Reads.tid' E.hV (good_D' E hC hI i) hD) h

end Bridges

/-! ### The input letters -/

/-- The string of label exponents as letters of the factors. -/
def vOf (Φ : Factors) (e : List ℤ) : List (GLetter Φ.n) :=
  (List.finRange Φ.n).flatMap fun (j : Fin Φ.n) =>
    List.replicate (e.getD j.val 0).natAbs (j, decide (0 ≤ e.getD j.val 0))

/-- The values of `finRange n` form `range n`. -/
theorem finRange_map_val' (n : ℕ) : (List.finRange n).map Fin.val = List.range n := by
  apply List.ext_getElem (by simp)
  intro i h1 h2
  simp

/-- The codes of the letters of an answer string are the listed answer string. -/
theorem vOf_codes (Φ : Factors) (fac : List ℕ) (hΦ : FactorsC.fac Φ = fac) (e : List ℤ) :
    (vOf Φ e).map (cl Φ) = ansStr fac e := by
  have hn : fac.length = Φ.n := by rw [← hΦ]; exact FactorsC.length_fac Φ
  unfold vOf ansStr
  rw [List.map_flatMap, hn, show List.range Φ.n = (List.finRange Φ.n).map Fin.val from (finRange_map_val' _).symm,
    List.flatMap_map]
  congr 1
  funext j
  simp [List.map_replicate, cl]

/-- **The listed checks of an answer entry** (Section 44), as facts of the model. -/
structure AnsH (M : Model s A) (g : GPart) (a : AnsC) : Prop where
  comb : ansComb s (nO s g) g.fac a = true
  ids : ∀ e ∈ ansIds (ltabOf s g) g.lets g.fac a, IdHolds (s.mat A) s.rows s.cols e
  mems : ∀ m ∈ ansMems (ltabOf s g) g.lets g.wraps g.fac a, witnessed s g m = true

namespace AnsH

variable {a : AnsC} (hA : AnsH M g a)
include hA

/-- The listed data of an input letter has nonempty words, valid object codes and valid summands. -/
theorem comb' : (0 < a.1.length ∧ 0 < a.2.2.1.1.length ∧ 0 < a.2.2.1.2.length) ∧ (∀ c ∈ a.1, c ≤ nO s g) ∧
    (∀ c ∈ a.2.2.1.1, c ≤ nO s g) ∧ (∀ x ∈ a.2.2.1.2, 0 < x.1.length ∧ ∀ c ∈ x.1, c ≤ s.dims.length) ∧
    ∀ i < g.fac.length, a.2.1.getD i 0 < 0 → ordAt g.fac i = 0 := by
  have h := hA.comb
  unfold ansComb at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at h
  exact ⟨h.1.1.1.1, h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩

/-- The presentation facts hold at the words of the answer. -/
theorem pres_h : PresH M g a.2.2.1.1 a.2.2.1.2 :=
  ⟨hA.comb'.1.2.2, fun x hx => List.ne_nil_of_length_pos (hA.comb'.2.2.2.1 x hx).1,
    fun x hx => (hA.comb'.2.2.2.1 x hx).2,
    fun x hx e he => hA.ids e (List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.2 ⟨x, hx, he⟩))),
    hA.ids _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_cons_self ..))),
    fun m hm => hA.mems m (List.mem_append_left _ hm)⟩

end AnsH

namespace BrAll

variable (Z : BrAll M Dt g) (HA : ∀ a ∈ g.ans, AnsH M g a)
include HA

/-- The entry of an input letter. -/
abbrev aE (i : Fin g.ans.length) : AnsC := g.ans.get i

omit HA in
/-- The listed answer entry at index `i` is the entry `aE i`. -/
theorem entOf_val (i : Fin g.ans.length) : entOf g.ans i.val = aE i := by
  simp only [entOf, aE, List.getD_eq_getElem _ _ i.isLt, List.get_eq_getElem]

/-- Every listed input letter satisfies the facts `AnsH` in the model. -/
theorem aH (i : Fin g.ans.length) : AnsH M g (aE i) := HA _ (List.get_mem _ _)

/-- The object of the source word of every answer is good. -/
theorem good_A (i : Fin g.ans.length) : GoodOb M.r (nO s g) (obL M (aE i).2.2.1.1) :=
  good_obL (List.ne_nil_of_length_pos (aH HA i).comb'.1.2.1) (aH HA i).comb'.2.2.1

/-- The letter list of the object of the source word of every answer is that word. -/
theorem ol_A (i : Fin g.ans.length) : M.r.ol (obL M (aE i).2.2.1.1) = (aE i).2.2.1.1 :=
  ol_obL M _ (List.ne_nil_of_length_pos (aH HA i).comb'.1.2.1)

/-- The presented object `A_Z` of an input letter. -/
def ansA (i : Fin g.ans.length) : PObj (genWordCat M.d Dt.G) :=
  (presL Z.E (good_A HA i) (ol_A HA i) (aH HA i).pres_h).obj

omit HA in
/-- The letter list of the strand of every answer string is the listed strand. -/
theorem strand_v (i : Fin g.ans.length) :
    M.r.ol (Spaces.Graded.strS Z.ltr (vOf Z.Φ (aE i).2.1)).V =
      (strandOf (ltabOf s g) g.lets (ansStr g.fac (aE i).2.1)).1 := by
  rw [← vOf_codes Z.Φ g.fac Z.hΦ]; exact (rd_strand Z.E Z.Φ Z.HL _).1

/-- The string of every listed input letter is valid. -/
theorem v_valid (i : Fin g.ans.length) : Z.Φ.Valid (vOf Z.Φ (aE i).2.1) := by
  intro x hx hneg
  simp only [vOf, List.mem_flatMap, List.mem_replicate] at hx
  obtain ⟨j, -, -, rfl⟩ := hx
  simp only [decide_eq_false_iff_not, not_le] at hneg
  have hj : j.val < g.fac.length := by rw [← Z.hΦ, FactorsC.length_fac]; exact j.isLt
  have h := (aH HA i).comb'.2.2.2.2 j.val hj hneg
  rw [← Z.hΦ, FactorsC.ordAt_fac] at h
  exact h

omit HA in
/-- The graded checks of the passing grading data, given the overlap tests. -/
@[reducible] def checks (hO : OverlapTests Z.rules) : GradedChecks (d := M.d) Dt.G :=
  ⟨Z.Φ, Z.ltr, Z.rules, Z.nchecks, hO⟩

section Objects

/-! The input letters on any objects with the listed letter lists. -/

variable (Zo : Fin g.ans.length → M.C) (hZo : ∀ i, M.r.ol (Zo i) = (aE i).1)

include hZo in
/-- Every input object is good. -/
theorem good_Z (i : Fin g.ans.length) : GoodOb M.r (nO s g) (Zo i) :=
  GoodOb.of_ol (hZo i) (List.ne_nil_of_length_pos (aH HA i).comb'.1.1) (aH HA i).comb'.2.1

/-- The embedding `e_Z : Z → A_Z v_Z` of an input letter: the map with the listed matrix. -/
def ansMap (i : Fin g.ans.length) :
    Zo i ⟶ (Z.ansA HA i).X ⊗ (Spaces.Graded.strS Z.ltr (vOf Z.Φ (aE i).2.1)).V :=
  slotMap M _ _ (aE i).2.2.2.1

include hZo in
/-- The answer map of every listed answer is read by its listed form. -/
theorem rd_ansMap (i : Fin g.ans.length) : Rd (ansE (ltabOf s g) g.lets g.fac (aE i)) (Z.ansMap HA Zo i) :=
  rd_slotMap' Z.E (good_Z HA Zo hZo i) ((good_A HA i).tensor (rd_strand Z.E Z.Φ Z.HL _).2.2.1) (hZo i)
    (by rw [M.r.ol_tensor, ol_A HA i, Z.strand_v i]) (fun e he => (aH HA i).ids e (List.mem_append_right _ he))

include hZo in
/-- Every answer map times its adjoint is a positive multiple of the identity. -/
theorem exists_cZ (i : Fin g.ans.length) :
    ∃ c : ℝ, 0 < c ∧ Z.ansMap HA Zo i ≫ M.d.adjoint (Z.ansMap HA Zo i) = (c : ℂ) • 𝟙 _ :=
  iso_of_listed' M Z.E.hV (good_Z HA Zo hZo i) (hZo i) (Z.rd_ansMap HA Zo hZo i)
    ((aH HA i).ids _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_cons_of_mem _ (List.mem_cons_self ..)))))
    ((aH HA i).ids _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))))))

include hZo in
/-- The projection of every listed input letter onto its string space is admissible. -/
theorem proj (i : Fin g.ans.length) :
    (Spaces.Graded.strS Z.ltr (vOf Z.Φ (aE i).2.1)).Adm (A := Z.ansA HA i) (B := Z.ansA HA i)
      (M.d.adjoint (Z.ansMap HA Zo i) ≫ Z.ansMap HA Zo i) := by
  have hm : ∀ m ∈ memsOf (presJ (aE i).2.2.1) (pairsT (ltabOf s g) (presJ (aE i).2.2.1)
      (pvT (ltabOf s g) g.lets g.wraps (ansStr g.fac (aE i).2.1)))
      (bendT (ltabOf s g) (strandOf (ltabOf s g) g.lets (ansStr g.fac (aE i).2.1)) (aE i).2.2.1.1
        (tcomp (tadj (ansE (ltabOf s g) g.lets g.fac (aE i))) (ansE (ltabOf s g) g.lets g.fac (aE i)))),
      witnessed s g m = true := fun m hm => (aH HA i).mems m (List.mem_append_right _ hm)
  have hv := vOf_codes Z.Φ g.fac Z.hΦ (aE i).2.1
  unfold ansE at hm
  rw [← hv] at hm
  have hJ := rd_presL Z.E (good_A HA i) (ol_A HA i) (aH HA i).pres_h
  have hE := Z.rd_ansMap HA Zo hZo i
  unfold ansE at hE
  rw [← hv] at hE
  have hf := Reads.tcomp (Reads.tadj hE) hE
  have hb := Z.rd_bendT (vOf Z.Φ (aE i).2.1) (good_A HA i) (good_A HA i) (ol_A HA i) hf
  have hY : ∀ p : (Z.ansA HA i).ι × (Z.flatPv (vOf Z.Φ (aE i).2.1)).ι, ∃ t ∈ pairsT (ltabOf s g)
      (presJ (aE i).2.2.1) (pvT (ltabOf s g) g.lets g.wraps ((vOf Z.Φ (aE i).2.1).map (cl Z.Φ))),
      Rd t (((Z.ansA HA i).tensor (Z.flatPv (vOf Z.Φ (aE i).2.1)).obj).j p) := fun p => by
    obtain ⟨t1, h1, r1⟩ := hJ p.1
    obtain ⟨t2, h2, r2⟩ := Z.rd_pvT (vOf Z.Φ (aE i).2.1) p.2
    exact ⟨_, mem_pairsT h1 h2, Reads.ttens Z.E.hV r1 r2 (good_greal Z.E.hsym _) (good_greal Z.E.hsym _)⟩
  have hmem := mem_of_witnessed (X := Z.ansA HA i) (Y := (Z.ansA HA i).tensor (Z.flatPv (vOf Z.Φ (aE i).2.1)).obj)
    Z.E hJ hY hb hm
  exact Mem.sim_tgt (PSim.tens (PSim.refl (Z.ansA HA i).pres) (Z.flatPv_sim _).symm) hmem

/-- **The input letters of the corner on given objects** (Section 44) from the listed checks of the answer
entries: the object of every input letter is any object with the listed letter list. -/
@[reducible] def inputsOn (hO : OverlapTests Z.rules) : GradedInputs Dt.G (Z.checks hO) where
  ι := Fin g.ans.length
  Z := Zo
  A := Z.ansA HA
  v i := vOf Z.Φ (aE i).2.1
  v_valid := Z.v_valid HA
  e := Z.ansMap HA Zo
  c i := Classical.choose (Z.exists_cZ HA Zo hZo i)
  c_pos i := (Classical.choose_spec (Z.exists_cZ HA Zo hZo i)).1
  e_iso i := (Classical.choose_spec (Z.exists_cZ HA Zo hZo i)).2
  proj := Z.proj HA Zo hZo

end Objects

/-- **The input letters of the corner** (Section 44) from the listed checks of the answer entries, each on the
object of its letter list. -/
def inputs (hO : OverlapTests Z.rules) : GradedInputs Dt.G (Z.checks hO) :=
  Z.inputsOn HA (fun i => obL M (aE i).1)
    (fun i => ol_obL M _ (List.ne_nil_of_length_pos (aH HA i).comb'.1.1)) hO

end BrAll

/-- **The input letters of passing grading data are read by the answer entries** (exact readings), on given objects
with the listed letter lists. -/
theorem GradRd.InRd.ofBrAll (Z : BrAll M Dt g) (HA : ∀ a ∈ g.ans, AnsH M g a) (Zo : Fin g.ans.length → M.C)
    (hZo : ∀ i, M.r.ol (Zo i) = (BrAll.aE i).1) (hO : OverlapTests Z.rules) :
    GradRd.InRd ⊥ M.r (s.mat A) s.rows s.cols VV (nO s g) g.lets g.fac g.ans (Z.inputsOn HA Zo hZo hO)
      Fin.val where
  fac_eq := Z.hΦ
  Z_ol z := by rw [BrAll.entOf_val]; exact hZo z
  Z_good z := BrAll.good_Z HA Zo hZo z
  A_ol z := by rw [BrAll.entOf_val]; exact BrAll.ol_A HA z
  A_good z := BrAll.good_A HA z
  A_rd z u := by
    rw [BrAll.entOf_val]
    exact .of_ex (rd_presL Z.E (BrAll.good_A HA z) (BrAll.ol_A HA z) (BrAll.aH HA z).pres_h u)
  v_codes z := by rw [BrAll.entOf_val]; exact vOf_codes Z.Φ g.fac Z.hΦ _
  e_rd z := by rw [BrAll.entOf_val]; exact Z.rd_ansMap HA Zo hZo z

end SymPlGH.Decision.Compile.Bal.Graded
