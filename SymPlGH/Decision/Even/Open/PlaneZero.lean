module

public import SymPlGH.Decision.Even.Open.EndClosed

/-!
# Certificates whose shape has no remainders

Theorem 42.1 at a passing certificate whose shape has no remainders. The roles then list no table
letter (`PcLaws.rem`), so every strand dimension is zero and a word carries an assignment only when it is empty
(`valid_zero`): the strand words of the good trees are empty and every region map is a scalar. The scalars read by
generated endomorphisms of the unit (`GenScalar`) give a family of plane maps (`scalarPlane`) whose states are read by
generated maps on every reading of the letters (`LGenState.of_scalar`). At the certificate these are the region maps
(`planeZero`): the closed trees are plane for them (`closedPlane_zero`), the old content has its normal form in them
with the scalar maps between words (`oldNF_zero`), and an open reduction over them gives the moves of the even branch
(`evenMoves_of_openReduction_zero`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Even.Open

open CategoryTheory MonoidalCategory SymPlGH.Decision.Compile SymPlGH.Decision.Compile.Bal
open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner Finset SymPlGH.TwoSorted
open SymPlGH.Decision.Run SymPlGH.Decision.Branch
open SymPlGH.Decision.Even.Cert (EvenLayout evenAug)
open SymPlGH.Decision.Arithmetic (sortedLam)

/-- With every dimension zero, a word carries an assignment only when the word and the assignment are empty. -/
theorem valid_zero {dim : ℕ → ℕ} (hdim : ∀ x, dim x = 0) {w : Word} {l : List ℕ} (h : Valid dim w l) :
    w = [] ∧ l = [] := by
  cases h with
  | nil => exact ⟨rfl, rfl⟩
  | cons hi _ => simp [hdim] at hi

/-! ### The scalar plane maps -/

section Scalar

variable {s : Shape} {lay : EvenLayout} {A : ℕ → FM} {M : Model (evenAug s lay) A} (Dt : M.WData)

/-- **A scalar read by a generated endomorphism of the unit.** -/
def GenScalar (z : ℂ) : Prop :=
  ∃ g : Spaces.Words.real (Spaces.Words.gl M.R M.D) .empty ⟶ Spaces.Words.real (Spaces.Words.gl M.R M.D) .empty,
    Spaces.Words.Generated M.d Dt.G g ∧ z = M.r.read g 0 0

/-- Zero is a generated scalar. -/
theorem genScalar_zero : GenScalar Dt 0 :=
  ⟨0, Spaces.Words.Generated.zero, by rw [FlatCat.read_zero]; rfl⟩

variable {Dt} (ht : Cert.TrivFlat M.r)

include ht in
/-- The realized empty word has size one. -/
theorem osz_empty :
    M.r.osz (Spaces.Words.real (Spaces.Words.gl M.R M.D)
      (.empty : Spaces.Word ((evenAug s lay).Sym ⊕ (evenAug s lay).Rem))) = 1 :=
  Cert.osz_unit' ht

include ht in
/-- One is a generated scalar. -/
theorem genScalar_one : GenScalar Dt 1 := by
  refine ⟨𝟙 _, Spaces.Words.Generated.id .empty, ?_⟩
  rw [Cert.read_id' ht, osz_empty ht]
  simp [fid]

include ht in
/-- Generated scalars are closed under products. -/
theorem genScalar_mul {z₁ z₂ : ℂ} (h₁ : GenScalar Dt z₁) (h₂ : GenScalar Dt z₂) : GenScalar Dt (z₁ * z₂) := by
  obtain ⟨g₁, hg₁, rfl⟩ := h₁
  obtain ⟨g₂, hg₂, rfl⟩ := h₂
  refine ⟨g₁ ≫ g₂, Spaces.Words.Generated.comp hg₁ hg₂, ?_⟩
  rw [Cert.read_comp' ht, osz_empty ht]
  simp [fmul, mul_comm]

variable (Dt) {dim : ℕ → ℕ} (hdim : ∀ x, dim x = 0)

include ht hdim in
/-- **The scalar plane maps**: with every dimension zero, the states whose values at the assignments are generated
scalars. -/
def scalarPlane : PlaneMaps dim ℂ where
  mem w t := ∀ l, Valid dim w l → GenScalar Dt (t l)
  ext hm e := fun l hl => e l hl ▸ hm l hl
  zero _ := fun _ _ => genScalar_zero Dt
  unit := fun _ _ => genScalar_one ht
  juxt hu hv := fun l hl => by
    obtain ⟨hw, rfl⟩ := valid_zero hdim hl
    obtain ⟨rfl, rfl⟩ := List.append_eq_nil_iff.1 hw
    exact genScalar_mul ht (hu [] List.Forall₂.nil) (hv [] List.Forall₂.nil)
  rot hm := fun l hl => by
    obtain ⟨hw, rfl⟩ := valid_zero hdim hl
    obtain ⟨rfl, rfl⟩ := List.append_eq_nil_iff.1 hw
    exact hm [] List.Forall₂.nil
  cup Y := fun l hl => by
    obtain ⟨hw, rfl⟩ := valid_zero hdim hl
    obtain ⟨rfl, -⟩ := List.append_eq_nil_iff.1 hw
    simpa using genScalar_one ht
  cap := @fun u Y v t hm l hl => by
    obtain ⟨hw, rfl⟩ := valid_zero hdim hl
    obtain ⟨rfl, rfl⟩ := List.append_eq_nil_iff.1 hw
    cases Y with
    | nil => exact hm [] List.Forall₂.nil
    | cons a Y =>
      beta_reduce
      rw [sumOver_eq_zero _ ⟨a, List.mem_cons_self, hdim a.1⟩]
      exact genScalar_zero Dt

/-- With every dimension zero, a state of the scalar plane maps is read by a generated map on every reading of the
letters. -/
theorem LGenState.of_scalar {ow : Letter → Spaces.Word ((evenAug s lay).Sym ⊕ (evenAug s lay).Rem)} {w : Word}
    {t : List ℕ → ℂ} (h : (scalarPlane Dt ht hdim).mem w t) : LGenState M Dt dim ow w t := by
  by_cases hw : w = []
  · subst hw
    obtain ⟨g, hg, hz⟩ := h [] List.Forall₂.nil
    refine ⟨g, hg, fun l hl => ?_⟩
    obtain rfl := valid_nil hl
    exact hz
  · exact ⟨0, Spaces.Words.Generated.zero, fun l hl => absurd (valid_zero hdim hl).1 hw⟩

end Scalar

/-- **Every scalar is read by a generated endomorphism of the unit.** -/
theorem genScalar_any {s : Shape} {lay : EvenLayout} {A : ℕ → FM} {M : Model (evenAug s lay) A} (Dt : M.WData)
    (ht : Cert.TrivFlat M.r) (z : ℂ) : GenScalar Dt z := by
  refine ⟨z • 𝟙 _, Spaces.Words.Generated.smul z (Spaces.Words.Generated.id .empty), ?_⟩
  rw [FlatCat.read_smul, Cert.read_id' ht, osz_empty ht]
  simp [fid]

/-! ### At a certificate without remainders -/

section Cert

variable {c : SheetCode} {cc : Option CycCode} {s : Shape} {A : ℕ → FM} {L : List ℝ}

/-- **A passing certificate whose shape has no remainders lists no table letter.** -/
theorem letters_nil_of_nrem (hv : Cert.evenValid Cert.moreQ c cc s = true)
    (hlits : (evenAug s (Cert.layOf s)).Lits L A) (hex : (evenAug s (Cert.layOf s)).Extra A) (h0 : s.nrem = 0) :
    (Cert.rolesOf s).letters = [] := by
  have hPc := Cert.pcLaws_of_moreP (Cert.evenValid_moreP_of_moreG (Cert.evenValid_moreG_of_moreQ hv)) hlits hex
  by_contra hne
  have := (hPc.rem 0 (List.length_pos_of_ne_nil hne) false).1
  omega

/-- At a passing certificate whose shape has no remainders every strand dimension is zero. -/
theorem dim_zero_of_nrem (hv : Cert.evenValid Cert.moreQ c cc s = true)
    (hlits : (evenAug s (Cert.layOf s)).Lits L A) (hex : (evenAug s (Cert.layOf s)).Extra A) (h0 : s.nrem = 0) :
    ∀ x, (Cert.rolesOf s).dim x = 0 := fun x =>
  roleDim_off (by rw [letters_nil_of_nrem hv hlits hex h0]; exact Nat.not_lt_zero x)

/-- **The region maps of a certificate without remainders**: the scalar plane maps of its slot model. -/
def planeZero (hv : Cert.evenValid Cert.moreQ c cc s = true) (hlits : (evenAug s (Cert.layOf s)).Lits L A)
    (hex : (evenAug s (Cert.layOf s)).Extra A) (ha : (evenAug s (Cert.layOf s)).ActionChecks A)
    (hs : ScalarRef (evenAug s (Cert.layOf s)) A) (hok : Cert.LayOK s (Cert.layOf s)) (h0 : s.nrem = 0) :
    PlaneMaps (Cert.rolesOf s).dim ℂ :=
  scalarPlane (Shape.slotModel ha).slotDt (Shape.slotModel_trivFlat ha hs hok.nsym) (dim_zero_of_nrem hv hlits hex h0)

/-- **Closed trees are plane** at a passing certificate without remainders (Theorem 42.1; its row is
allowed by Lemma 14.22):
every scalar is generated there. -/
theorem closedPlane_zero (hv : Cert.evenValid Cert.moreQ c cc s = true) (hlits : (evenAug s (Cert.layOf s)).Lits L A)
    (hex : (evenAug s (Cert.layOf s)).Extra A) (ha : (evenAug s (Cert.layOf s)).ActionChecks A)
    (hs : ScalarRef (evenAug s (Cert.layOf s)) A) (hok : Cert.LayOK s (Cert.layOf s)) (h0 : s.nrem = 0) :
    ClosedPlane (kitOf s (Cert.layOf s) A (Cert.rolesOf s)) (List.range (Cert.rolesOf s).letters.length)
      (decsOf (Cert.rolesOf s)) (planeZero hv hlits hex ha hs hok h0) :=
  fun _ _ _ _ _ _ _ _ _ _ _ _ => genScalar_any _ (Shape.slotModel_trivFlat ha hs hok.nsym) _

/-- **The scalar maps between words**: the maps whose values at the pairs of assignments are generated scalars. -/
def ScalarMap {M : Model (evenAug s (Cert.layOf s)) A} (Dt : M.WData) (dim : ℕ → ℕ) (X Y : Word)
    (J : List ℕ → List ℕ → ℂ) : Prop :=
  ∀ y x, Valid dim Y y → Valid dim X x → GenScalar Dt (J y x)

/-- **The old content has the normal form** at a passing certificate without remainders (Theorem 42.1; Lemma 14.20): a
state of
the scalar plane maps is a single term with no vacua and a scalar map, or vanishes on its word. -/
theorem oldNF_zero (hv : Cert.evenValid Cert.moreQ c cc s = true) (hlits : (evenAug s (Cert.layOf s)).Lits L A)
    (hex : (evenAug s (Cert.layOf s)).Extra A) (ha : (evenAug s (Cert.layOf s)).ActionChecks A)
    (hs : ScalarRef (evenAug s (Cert.layOf s)) A) (hok : Cert.LayOK s (Cert.layOf s)) (h0 : s.nrem = 0) :
    OldNF (kitOf s (Cert.layOf s) A (Cert.rolesOf s)).dim (kitOf s (Cert.layOf s) A (Cert.rolesOf s)).q
      (kitOf s (Cert.layOf s) A (Cert.rolesOf s)).pass (certBank (Cert.bankRolesOf s))
      (certVac (Cert.bankRolesOf s) ((evenAug s (Cert.layOf s)).mat A))
      (planeZero hv hlits hex ha hs hok h0).mem
      (ScalarMap (Shape.slotModel ha).slotDt (Cert.rolesOf s).dim) := by
  intro Y t hY
  have hdim := dim_zero_of_nrem hv hlits hex h0
  by_cases hY0 : Y = []
  · subst hY0
    refine ⟨[⟨none, none, fun y _ => t y⟩], fun y hy => ?_, fun τ hτ => ?_⟩
    · obtain rfl := valid_nil hy
      simp [NFTerm.state, NFTerm.word, vacProd, sumOver]
    · rw [List.mem_singleton] at hτ
      subst hτ
      refine ⟨fun M hM => by simp at hM, fun M hM => by simp at hM, fun y x hy _ => ?_, fun sh => ?_⟩
      · obtain rfl := valid_nil hy
        exact hY [] List.Forall₂.nil
      · intro i j _ _ y' x hy' hx
        obtain rfl := valid_nil hy'
        obtain rfl := valid_nil hx
        simp only [sumOver, NFTerm.word, Option.toList_none, List.append_nil]
        ring
  · exact ⟨[], fun y hy => absurd (valid_zero hdim hy).1 hY0, fun τ hτ => absurd hτ List.not_mem_nil⟩

/-- **The containment from the open reduction at a certificate without remainders** (Theorem 42.1): an open reduction of
every neutral table over the scalar plane maps of the certificate, read on the replica colours of the marks, gives the
moves of the even branch. -/
theorem evenMoves_of_openReduction_zero (hv : Cert.evenValid Cert.moreQ c cc s = true)
    (hok : Cert.LayOK s (Cert.layOf s))
    (hq : (Cert.layOf s).q ^ 4 = (Cert.layOf s).kd (Cert.layOf s).mk) (h0 : s.nrem = 0)
    {entryPeriod : ℕ} {Pr : Presentation (Cert.layOf s).q (Cert.layOf s).q} {Rp : ResiduePalette Pr}
    {Dp : FramedProductData Pr Rp} (Cy : FramedCyclicPresentation Dp entryPeriod) (h3 : Nat.Coprime 3 Cy.tagPeriod)
    (hred : ∀ (A : ℕ → FM) {L : List ℝ} (hlits : (evenAug s (Cert.layOf s)).Lits L A)
      (hex : (evenAug s (Cert.layOf s)).Extra A) (ha : (evenAug s (Cert.layOf s)).ActionChecks A)
      (_hD : (Shape.slotModel ha).slotDt.Matches)
      (_hl : (Shape.slotModel ha).ListedChecksAt (Shape.slotModel ha).slotDt)
      (hs : ScalarRef (evenAug s (Cert.layOf s)) A)
      (h : EvenFlat (Shape.slotModel ha).r (Shape.slotModel ha).R (Shape.slotModel ha).D)
      (hP : (Shape.slotModel ha).slotDt.P.Unitary (Shape.slotModel ha).d)
      (hE : (Shape.slotModel ha).slotDt.E.Isometric (Shape.slotModel ha).d),
      OpenReduction (kitL s (Cert.layOf s) A (Cert.rolesOf s)) (planeZero hv hlits hex ha hs hok h0) Cy
        sortedLam
        (Cert.markEquiv (Shape.slotModel ha) _ h hP hE (Cert.layOf s)
          (Cert.mkOf (Shape.slotModel ha) _ h hP hE hok) hq)) :
    Cert.EvenMoves s (Cert.layOf s) hok hq Cy := by
  refine evenMoves_of_reductions hv hok hq Cy h3 fun A L hlits hex ha hD hl hs h hP hE => ?_
  have hnil := letters_nil_of_nrem hv hlits hex h0
  exact ⟨fun _ => .empty, planeZero hv hlits hex ha hs hok h0,
    fun a ha' => absurd ha' (by rw [hnil]; exact Nat.not_lt_zero _),
    fun _ _ hm => LGenState.of_scalar (Shape.slotModel ha).slotDt (Shape.slotModel_trivFlat ha hs hok.nsym)
      (dim_zero_of_nrem hv hlits hex h0) hm, hred A hlits hex ha hD hl hs h hP hE⟩

end Cert

end SymPlGH.Decision.Even.Open
