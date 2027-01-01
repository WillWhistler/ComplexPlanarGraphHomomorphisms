module

public import SymPlGH.Paper.Section14RecordAssemblyFinalEntranceHolds
public import SymPlGH.Paper.Section14RecordAssemblyConcreteMoves
public import SymPlGH.Paper.Section14RecordAssemblyConcreteBoxForms
public import SymPlGH.Paper.Section14RecordKitCorrespondFaces
public import SymPlGH.Paper.Section14RecordKitCorrespondSeed
public import SymPlGH.Paper.Section14RecordEntranceFormsSoundPairs
public import SymPlGH.Paper.Section14RecordEntranceRunInv
public import SymPlGH.Paper.Section14RecordEntranceFormsCount

/-!
# The record of the entrance at the matrix of the datum (Lemma 14.21)

At the matrix of the datum the record of the entrance `concreteEntrance` holds (`concreteEntrance_holds`): the class
wires, readouts and boxes of the kit at the entrance are those of the route (`routeEntranceTreeKit`,
`routeEntranceValueKit'`, `routeEntranceFaceKit`), the seed state keeps the invariant of the unmarked open states
(`routeSeed_uinv`), the plane maps of the kit are closed under complex multiples, and the forms of the entrance are
sound (`routeEntranceFormsKit`): every node of the program of `D₀` writes listed letters (`routeEntrance_onWord`) and
every bank wire of the contents of the faces is a wire of a bank (`routeEntranceBanks_bank`). With the counts of the
entrance this is the entrance clause of the run up to the invariant of the expansion (`concreteEntrance_spec`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.TwoSorted SymPlGH.Record SymPlGH SymPlGH.Source SymPlGH.NativeOwner
open SymPlGH.Decision.Even.Open SymPlGH.Paper.Section14OpenUnmarked
open SymPlGH.Paper.Section14RecordKit SymPlGH.Paper.WireSystemRoute

/-! ## The letters of a program of leaves -/

/-- **Every node of a program of leaves and duals writes listed letters** when its leaves are on listed letters. -/
theorem onWord_of_leaves (ws : WordProgram) (h : ProgramOfLeaves ws) (L : List ℕ)
    (hL : ∀ (i : ℕ) (hi : i < ws.length) (a : ℕ) (b : Bool), ws[i] = .letter a b → a ∈ L) :
    ∀ p < ws.length, MagicBlocks.OnWord L (ws.word p) := by
  intro i hi
  induction i using Nat.strong_induction_on with
  | _ i ih =>
  rcases h i hi with ⟨a, b, hab⟩ | ⟨q, hq, hd⟩
  · rw [word_letter ws i hi a b hab]
    intro y hy
    rw [List.mem_singleton] at hy
    subst hy
    exact hL i hi a b hab
  · rw [word_dual ws i hi q hq hd]
    intro y hy
    simp only [WordNode.dualWord, List.mem_map, List.mem_reverse] at hy
    obtain ⟨z, hz, rfl⟩ := hy
    exact ih q hq (by omega) z hz

/-! ## The bank wires of the contents of the faces -/

section Banks

variable {n : ℕ} {P : Presentation n n} {R : ResiduePalette P} {D : FramedProductData P R}
variable {C : EntranceCodes} {x : Input D} {wt : PublicExteriorSite (seedGraph x) → ℕ}
variable {K : RecordKit} {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}
  (ops : KitFormOps K Kt letters bank Gen) {B : EntranceBoxData}

/-- The wires of a form are on the banks of their sides. -/
def GoodWires (bank : Bool → ℕ → Prop) (w : Option ℕ × Option ℕ) : Prop := OptBank bank true w.1 ∧ OptBank bank false w.2

theorem wiresOf_bank {w : Option ℕ × Option ℕ} (h : GoodWires bank w) : ∀ b ∈ wiresOf w, ∃ s, bank s b := by
  intro b hb
  rcases List.mem_append.1 hb with hb | hb
  · exact ⟨true, h.1 b (Option.mem_toList.1 hb)⟩
  · exact ⟨false, h.2 b (Option.mem_toList.1 hb)⟩

variable (hw : ∀ p, MagicBlocks.OnWord letters ((entranceAt C x wt).program.word p))
  (hB : EntranceBoxForms C x wt K Kt bank Gen B)
include hw

theorem rotW_good (p : ℕ) {R L : Option ℕ} (h : GoodWires bank (R, L)) : GoodWires bank (rotW C x wt ops p R L) := by
  refine ⟨fun b hb => ?_, fun b hb => ?_⟩
  · obtain ⟨b₀, hb₀, rfl⟩ := Option.mem_map.1 hb
    exact ops.rotWire_bank true _ b₀ (h.1 b₀ hb₀) (hw p)
  · obtain ⟨b₀, hb₀, rfl⟩ := Option.mem_map.1 hb
    exact ops.rotWire_bank false _ b₀ (h.2 b₀ hb₀) (hw p)

omit hw in
theorem gatherW_good {w₁ w₂ : Option ℕ × Option ℕ} (h₁ : GoodWires bank w₁) (h₂ : GoodWires bank w₂) :
    GoodWires bank (gatherW ops w₁.1 w₁.2 w₂.1 w₂.2) :=
  ⟨ops.gather_bankR _ _ _ _ h₁.1 h₁.2 h₂.1 h₂.2, ops.gather_bankL _ _ _ _ h₁.1 h₁.2 h₂.1 h₂.2⟩

include hB

theorem dartW_good (d : Fin (board D x).dartCount) :
    GoodWires bank (dartW C x wt ops B d).2 ∧ ∀ b ∈ (dartW C x wt ops B d).1, ∃ s, bank s b := by
  have hpos := halfDegree_pos x (dartSite x d)
  unfold dartW sectorW
  split_ifs with h1 h2 h3
  · have h := hB.wbox (dartSite x d)
    exact ⟨⟨h.1, h.2.1⟩, wiresOf_bank ⟨h.1, h.2.1⟩⟩
  · exact ⟨⟨fun _ h => by simp at h, fun _ h => by simp at h⟩, fun _ h => by simp at h⟩
  · have h := hB.split (dartSite x d) (sectorIndex x d + 1) (by omega) (by omega)
    have g : GoodWires bank (B.sR (shoreSide (dartSite x d)) (halfDegree x (dartSite x d)) (sectorIndex x d + 1),
        B.sL (shoreSide (dartSite x d)) (halfDegree x (dartSite x d)) (sectorIndex x d + 1)) := ⟨h.1, h.2.1⟩
    have g' := rotW_good ops hw (siteOffset x (dartSite x d) + halfDegree x (dartSite x d) + (sectorIndex x d + 1)) g
    refine ⟨g', fun b hb => ?_⟩
    rcases List.mem_append.1 hb with hb | hb
    · exact wiresOf_bank g b hb
    · exact wiresOf_bank g' b hb
  · have h := hB.split (dartSite x d) (halfDegree x (dartSite x d)) (by omega) le_rfl
    have g : GoodWires bank (B.sR (shoreSide (dartSite x d)) (halfDegree x (dartSite x d)) (halfDegree x (dartSite x d)),
        B.sL (shoreSide (dartSite x d)) (halfDegree x (dartSite x d)) (halfDegree x (dartSite x d))) := ⟨h.1, h.2.1⟩
    have g' := rotW_good ops hw (siteOffset x (dartSite x d) + 2 * halfDegree x (dartSite x d)) g
    have hw' := hB.wbox (dartSite x d)
    have gw : GoodWires bank (B.wR (wt (dartSite x d)), B.wL (wt (dartSite x d))) := ⟨hw'.1, hw'.2.1⟩
    have gg := gatherW_good ops g' gw
    refine ⟨gg, fun b hb => ?_⟩
    simp only [List.mem_append] at hb
    rcases hb with ((hb | hb) | hb) | hb
    · exact wiresOf_bank g b hb
    · exact wiresOf_bank g' b hb
    · exact wiresOf_bank gw b hb
    · exact wiresOf_bank gg b hb

theorem pairBankW_good (dR dL : Fin (board D x).dartCount) :
    GoodWires bank (pairBankW C x wt ops B dR dL).2 ∧ ∀ b ∈ (pairBankW C x wt ops B dR dL).1, ∃ s, bank s b := by
  have ge : GoodWires bank (B.eR, B.eL) := ⟨hB.edge.1, hB.edge.2.1⟩
  have g₁ := rotW_good ops hw (dartKeepDual x dR) ge
  obtain ⟨gR, hR⟩ := dartW_good ops hw hB dR
  have g₂ := gatherW_good ops g₁ gR
  have g₃ := rotW_good ops hw (dartKeepDual x dL) g₂
  obtain ⟨gL, hL⟩ := dartW_good ops hw hB dL
  have g₄ := gatherW_good ops g₃ gL
  refine ⟨g₄, fun b hb => ?_⟩
  simp only [pairBankW, List.mem_append] at hb
  rcases hb with (((((hb | hb) | hb) | hb) | hb) | hb) | hb
  · exact wiresOf_bank ge b hb
  · exact wiresOf_bank g₁ b hb
  · exact hR b hb
  · exact wiresOf_bank g₂ b hb
  · exact wiresOf_bank g₃ b hb
  · exact hL b hb
  · exact wiresOf_bank g₄ b hb

theorem pairsRestW_good : ∀ (l : List (Fin (board D x).dartCount)) (w : Option ℕ × Option ℕ), GoodWires bank w →
    GoodWires bank (pairsRestW C x wt ops B l w).2 ∧ ∀ b ∈ (pairsRestW C x wt ops B l w).1, ∃ s, bank s b
  | dR :: dL :: l, w, h => by
    obtain ⟨gp, hp⟩ := pairBankW_good ops hw hB dR dL
    have gg := gatherW_good ops h gp
    obtain ⟨gr, hr⟩ := pairsRestW_good l _ gg
    refine ⟨gr, fun b hb => ?_⟩
    simp only [pairsRestW, List.mem_append] at hb
    rcases hb with (hb | hb) | hb
    · exact hp b hb
    · exact wiresOf_bank gg b hb
    · exact hr b hb
  | [], w, h => ⟨h, fun _ hb => by simp [pairsRestW] at hb⟩
  | [_], w, h => ⟨h, fun _ hb => by simp [pairsRestW] at hb⟩

theorem faceW_bank (d : Fin (board D x).dartCount) : ∀ b ∈ (faceW C x wt ops B d).1, ∃ s, bank s b := by
  unfold faceW
  split
  · next dR dL l _ =>
    obtain ⟨gp, hp⟩ := pairBankW_good ops hw hB dR dL
    obtain ⟨-, hr⟩ := pairsRestW_good ops hw hB l _ gp
    intro b hb
    rcases List.mem_append.1 hb with hb | hb
    · exact hp b hb
    · exact hr b hb
  · intro b hb
    simp at hb

/-- **Every bank wire of the contents of the faces of `D₀` is a wire of a bank.** -/
theorem entranceBanks_bank : ∀ b ∈ entranceBanks C x wt ops B, ∃ s, bank s b := by
  unfold entranceBanks
  generalize faceStarts x = ds
  induction ds with
  | nil => intro b hb; simp [facesW] at hb
  | cons d ds ih =>
    intro b hb
    rcases List.mem_append.1 hb with hb | hb
    · exact faceW_bank ops hw hB d b hb
    · exact ih b hb

end Banks

section Route

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  (x : Input D) {period' : ℕ} (Cp : FramedCyclicPresentation D period')

/-! ## The kits of the entrance at the route -/

/-- **The class wires and readouts of the kit at the entrance of an instance** (Lemma 14.21). -/
theorem routeEntranceTreeKit :
    EntranceTreeKit (routeCodes X Cp.tagPeriod) x (routeWt X Cp.tagPeriod x) (routeEntKit X)
      (routeVcp X Cp.tagPeriod x) where
  str_eq := (routeEntranceFaceKit X x Cp).strip
  dec_eq := (routeEntranceFaceKit X x Cp).dec
  readout_eq v := by
    rw [routeCodes_readout X Cp.tagPeriod (routeWt_lt X x Cp v), routeKeyStateIdx_wt X x Cp v]
    rfl

/-- **The identities of the entrance of an instance at the codes of the route** (Lemma 14.21). -/
theorem routeEntranceValueKit' :
    EntranceValueKit (routeCodes X Cp.tagPeriod) x (routeWt X Cp.tagPeriod x) (routeEntKit X)
      (routeVcp X Cp.tagPeriod x) (recordKit X Cp.tagPeriod) (routeBlocks X).letters := by
  have h := routeEntranceValueKit X x Cp { routeCodes X Cp.tagPeriod with vscalar := keyScalarIdx } (fun _ => rfl) rfl
  obtain ⟨lam, hlam⟩ := h.weight
  exact { h with
    weight := ⟨lam, fun v => ⟨(hlam v).1, by
      rw [routeCodes_vscalar X Cp.tagPeriod (routeWt_lt X x Cp v)]
      exact (hlam v).2⟩⟩
    edge := h.edge }

set_option maxHeartbeats 1600000 in
/-- **The seed state of an instance keeps the invariant of the unmarked open states** at the kit of the route. -/
theorem routeSeed_uinv :
    UInv (concreteKt X) (routeBlocks X).letters (routeBlocks X).decs (concretePM X)
      ((instSeedMap x).ustate (routeEntKit X) (routeVcp X Cp.tagPeriod x) (instCn x)) :=
  instSeedMap_uinv x (routeEntKit X) (routeVcp X Cp.tagPeriod x) (instCn x) (instCn_naming x) routeEntKit_laws
    (fun v => routeVCoupon_dec X (shoreSide v) (routeSiteKey_spec X x Cp v).1) (concretePM X)
    (fun s j h₁ h₂ => routeEntKit_jn_plane X s j h₁ h₂)
    (fun v => routeVCoupon_plane X (shoreSide v) (routeSiteKey_spec X x Cp v).1)
    (routeEntKit_edge_plane X) (routeEntranceValueKit' X x Cp).grades

/-- **The plane maps of the kit are closed under complex multiples.** -/
theorem concretePM_smul (c : ℂ) :
    ∀ w t, (concretePM X).mem w t → (concretePM X).mem w fun l => c * t l := by
  rintro w t ⟨c₀, t₀, h, e⟩
  exact ⟨c * c₀, t₀, h, fun l vl => by show c * t l = _; rw [e l vl, mul_assoc]⟩

/-! ## The letters of the program of the entrance -/

theorem routeLetters_of_lt {c : ℕ} (h : c < 8 * routeBound X + 8) (hne : routeWl X c ≠ []) :
    c ∈ (routeBlocks X).letters :=
  (routeBlocks X).mem_letters.2 ⟨h, hne⟩

theorem strBlock_mem_letters (s : Bool) {j : ℕ} (hj₁ : 1 ≤ j) (hj : j ≤ (routeEnt X).N) :
    strBlock s j ∈ (routeBlocks X).letters := by
  refine routeLetters_of_lt X ?_ ?_
  · have hs := Bool.toNat_le s
    unfold strBlock routeBound
    omega
  · rw [routeWl_str hj₁ hj]
    exact routeEnt_str_ne X hj₁ hj

theorem zBlock_mem_letters (s s' : Bool) {k : ℕ} (hk : k < (routeEnt X).fieldCount s') (hss : s = s') :
    zBlock s k ∈ (routeBlocks X).letters := by
  refine routeLetters_of_lt X ?_ ?_
  · have hs := Bool.toNat_le s
    have hf : (routeEnt X).fieldCount s' ≤ (routeEnt X).fieldCount false + (routeEnt X).fieldCount true := by
      cases s' <;> omega
    unfold zBlock routeBound
    omega
  · subst hss
    rw [routeWl_z hk]
    exact (routeEnt X).zwordNe s k hk

theorem classWire_mem_letters (r : ℕ) (s : Bool) (m j : ℕ) :
    (routeCodes X r).classWire s m j ∈ (routeBlocks X).letters := by
  rw [routeCodes_classWire]
  have := Nat.mod_lt (j - 1) (routeEnt X).N_pos
  refine strBlock_mem_letters X s ?_ ?_ <;> unfold gradeOf <;> omega

/-- **The leaves of the program of the entrance are on listed letters.** -/
theorem routeEntrance_letter_mem {a : ℕ} {b : Bool}
    (hm : WordNode.letter a b ∈ (entranceAt (routeCodes X Cp.tagPeriod) x (routeWt X Cp.tagPeriod x)).program) :
    a ∈ (routeBlocks X).letters := by
  change WordNode.letter a b ∈ (seedSites x).flatMap fun v => siteProgram (routeCodes X Cp.tagPeriod) (shoreSide v)
    ((routeCodes X Cp.tagPeriod).readoutWire (routeWt X Cp.tagPeriod x v)) (halfDegree x v) (siteOffset x v) at hm
  obtain ⟨v, -, hv⟩ := List.mem_flatMap.1 hm
  obtain ⟨j, -, hj⟩ := List.mem_map.1 hv
  unfold siteNode at hj
  split_ifs at hj
  · cases hj
    rw [routeCodes_readoutWire X Cp.tagPeriod (routeWt_lt X x Cp v), routeKeyStateIdx_wt X x Cp v]
    exact zBlock_mem_letters X _ (shoreSide v) (routeSiteKey_spec X x Cp v).1 (by rw [routeKeyAt_wt X x Cp v]; rfl)
  · cases hj
    exact classWire_mem_letters X _ _ _ _
  · cases hj
    exact classWire_mem_letters X _ _ _ _

/-- **Every node of the program of the entrance writes listed letters.** -/
theorem routeEntrance_onWord (p : ℕ) :
    MagicBlocks.OnWord (routeBlocks X).letters
      ((entranceAt (routeCodes X Cp.tagPeriod) x (routeWt X Cp.tagPeriod x)).program.word p) := by
  by_cases hp : p < (entranceAt (routeCodes X Cp.tagPeriod) x (routeWt X Cp.tagPeriod x)).program.length
  · refine onWord_of_leaves _ (entrance_programOfLeaves _ _ _) _ (fun i hi a b hab => ?_) p hp
    have hm := List.getElem_mem hi
    rw [hab] at hm
    exact routeEntrance_letter_mem X x Cp hm
  · rw [word_eq_nil _ p (by omega)]
    intro a ha
    simp at ha

/-- **The forms of the entrance of an instance at the matrix of the datum** (proof of Lemma 14.23, `Boxes`). -/
theorem routeEntranceFormsKit (W : RouteWireSystem X) :
    EntranceFormsKit (routeCodes X Cp.tagPeriod) x (routeWt X Cp.tagPeriod x) (routeFormOps X Cp.tagPeriod)
      (concreteBoxes X Cp.tagPeriod) where
  dim := recordKit_dim X Cp.tagPeriod
  pass := ⟨(kitLaws W (routeBlocks X)).magic, (kitLaws W (routeBlocks X)).mate⟩
  closure := by
    rw [recordKit_dim X Cp.tagPeriod]
    exact routeGen_mapClosure X _
  rotInv := rfl
  bankLetters _ _ h := recordKit_bank_letters X Cp.tagPeriod _ _ (routeBank_kit Cp.tagPeriod h)
  bankKit _ _ h := routeBank_kit Cp.tagPeriod h
  genKit _ h := routeGen_kit Cp.tagPeriod h
  onWord p _ := routeEntrance_onWord X x Cp p
  classWires := (routeEntranceFaceKit X x Cp).classWires
  boxes := concreteBoxes_forms X x Cp

/-- **Every bank wire of the contents of the faces of the entrance is a wire of a bank of the route.** -/
theorem routeEntranceBanks_bank :
    ∀ b ∈ entranceBanks (routeCodes X Cp.tagPeriod) x (routeWt X Cp.tagPeriod x) (routeFormOps X Cp.tagPeriod)
      (concreteBoxes X Cp.tagPeriod), ∃ s, routeBank X s b :=
  entranceBanks_bank (routeFormOps X Cp.tagPeriod) (routeEntrance_onWord X x Cp) (concreteBoxes_forms X x Cp)

/-- **The nodes of the program of the record of the entrance write listed letters.** -/
theorem concreteEntrance_onWord : ∀ p < (concreteEntrance X Cp x).program.length,
    MagicBlocks.OnWord (routeBlocks X).letters ((concreteEntrance X Cp x).program.word p) := by
  refine onWord_of_leaves _ (entranceWithForms_programOfLeaves _ _ _ _ _ _ _) _ fun i hi a b hab => ?_
  have hm := List.getElem_mem hi
  rw [hab] at hm
  rw [entranceWithForms_program] at hm
  rcases List.mem_append.1 hm with hm | hm
  · exact routeEntrance_letter_mem X x Cp hm
  · obtain ⟨c, hc, he⟩ := List.mem_map.1 hm
    cases he
    obtain ⟨s, hs⟩ := routeEntranceBanks_bank X x Cp c hc
    exact recordKit_bank_letters X Cp.tagPeriod s c (routeBank_kit Cp.tagPeriod hs)

/-- **The record of the entrance at the matrix of the datum holds** (Lemma 14.21). -/
theorem concreteEntrance_holds (W : RouteWireSystem X) :
    Holds D (recordKit X Cp.tagPeriod) (concreteKt X) (routeBlocks X).letters (routeBlocks X).decs (concretePM X) x
      (concreteEntrance X Cp x) := by
  have hk := routeEntranceFormsKit X x Cp W
  have hcov : ∀ b ∈ entranceBanks (routeCodes X Cp.tagPeriod) x (routeWt X Cp.tagPeriod x)
      (routeFormOps X Cp.tagPeriod) (concreteBoxes X Cp.tagPeriod), b ∈ entranceBanks (routeCodes X Cp.tagPeriod) x
        (routeWt X Cp.tagPeriod x) (routeFormOps X Cp.tagPeriod) (concreteBoxes X Cp.tagPeriod) := fun _ h => h
  exact entranceWithForms_holds (routeFormOps X Cp.tagPeriod) (concreteBoxes X Cp.tagPeriod) _
    (routeEntranceTreeKit X x Cp) (routeEntranceValueKit' X x Cp) (routeEntranceFaceKit X x Cp)
    (recordKit_dim X Cp.tagPeriod) (routeSeed_uinv X x Cp) (concretePM_smul X _)
    (entranceWithForms_runInv hk hcov (recordKit_arity X Cp.tagPeriod)) (concreteEntrance_onWord X x Cp)
    (entranceWithForms_forms hk hcov).1

/-- **The counts of the record of the entrance at the matrix of the datum**: exponent `|E|/2`, `2|E|` darts, at most
`18|E|` program nodes and at most `33|G|` expression nodes. -/
theorem concreteEntrance_counts :
    (concreteEntrance X Cp x).q = edges D x / 2 ∧ (concreteEntrance X Cp x).graph.count = 2 * edges D x ∧
      (concreteEntrance X Cp x).programNodes ≤ 18 * edges D x ∧
      (concreteEntrance X Cp x).exprNodes ≤ 33 * gsize D x := by
  refine ⟨entranceWithForms_q _ _ _, ?_, entranceWithForms_programNodes_le ..,
    entranceWithForms_exprNodes_le ..⟩
  unfold concreteEntrance
  rw [(entranceWithForms_shape ..).1]
  exact count_dartCode x

/-- **The entrance clause of the run at the matrix of the datum** (Lemma 14.21 with the counts of the entrance), from
the invariant of the expansion at the entrance. -/
theorem concreteEntrance_spec (W : RouteWireSystem X)
    (hplus : ∀ x, PlusInv (concreteCat X) (recordKit X Cp.tagPeriod) (concreteEntrance X Cp x)) :
    EntranceSpec D (recordKit X Cp.tagPeriod) (concreteKt X) (routeBlocks X).letters (routeBlocks X).decs
      (concretePM X) (concreteCat X) (concreteEntrance X Cp) := fun x =>
  ⟨concreteEntrance_holds X x Cp W, (concreteEntrance_counts X x Cp).1, (concreteEntrance_counts X x Cp).2.1,
    (concreteEntrance_counts X x Cp).2.2.1, (concreteEntrance_counts X x Cp).2.2.2, hplus x⟩

end Route

end SymPlGH.Paper.Section14Record
