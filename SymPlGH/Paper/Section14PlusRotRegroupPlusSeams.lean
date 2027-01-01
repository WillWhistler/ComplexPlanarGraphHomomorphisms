module

public import SymPlGH.Paper.Section14PlusRotRegroupPlusOcc
public import SymPlGH.Paper.Section14PlusRotRegroupWrapsOK
public import SymPlGH.Paper.Section14DiscLinkedRot

/-!
# The local tensors of the sides and the seams of a rotated form at the expansion (Lemma 14.36, with Lemma 14.43)

At a map of a rotated form of a record, read with the legs of the discs, the inclusions (the counters `0`, `1`) have a
reader on the wire of their source and identities elsewhere, the adjoints (the counters `2`, `3`) identities on all
legs (`discLeg_rotMap_eq`). So at the expansion at the matrix of the datum:

* `inclOcc_plus`, `adjOcc_plus`: an inclusion of a wire spelled `(N, true)` into the colour wires, with two keys, and
  an adjoint, with one key, have their keys, their words, are right-linear, commute with the left action and keep the
  permutation of their words;
* `sidePieces_plus`: so do the inclusion and the adjoint of a side read from its strings (`SideSpec`);
* `seamAt_plus`, `seamOK_plus`: so do those of a seam, and the conditions at a seam hold (`SeamOK`);
* `wrapsOK_plus`: the conditions at all ports and seams of the wraps hold (`WrapsOK`);
* `chainSeams_plus`, `chainSeamKeys_plus`: the chain of a side that is a map `β` has its seams, with fitting keys.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Composite

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Paper.Section14Record SymPlGH.Evaluation.Odd.Record
open SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle
open SymPlGH.Paper.Section14RecordKit

attribute [local instance] Classical.propDecidable
attribute [local instance] PTData.grp

/-! ## Legs and counts -/

theorem plusVarCount_readsAt_id {P : PlusData} (Cat : PlusCatalogue P) (ws : WordProgram)
    (lg : ℕ → Letter → CExpr P.R.signature) :
    ∀ (off : ℕ) (w : Word), (∀ o a, off ≤ o → lg o a = .identity (Cat.leafAddr ws a, false)) →
      plusVarCount (Cat.readsAt ws lg off w) = 0
  | _, [], _ => rfl
  | off, a :: w, hid => by
      have ih := plusVarCount_readsAt_id Cat ws lg (off + 1) w (fun o b ho => hid o b (by omega))
      simp only [PlusCatalogue.readsAt, plusVarCount, hid off a le_rfl, ih]

/-- **The legs of the discs at a map of a rotated form**: a reader at the source of each inclusion, identities
elsewhere. -/
theorem discLeg_rotMap_eq {P : PlusData} (Cat : PlusCatalogue P) (K : RecordKit) {r : Record} {i tR tL j k : ℕ}
    (he : r.exprs[i]? = some (.rotMap tR tL j k)) (jj o : ℕ) (a : Letter) :
    Record.discLeg Cat K r i jj o a =
      if jj < 2 ∧ o = 0 then .read (P.X.letterOf a) else .identity (Cat.leafAddr r.program a, false) := by
  split_ifs with h
  · obtain ⟨h1, rfl⟩ := h
    exact discLeg_rotMap_incl Cat K he h1 a
  · exact discLeg_rotMap_other Cat K he h a

section Plus

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  {X : RouteEntrance D DL DR C} [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  (K : RecordKit) {r : Record}

set_option hygiene false in
local notation "𝐃𝐭" => plusPTData X (routeTyping X) (kitExtra X (routeBlocks X) (routeBanks X))
set_option hygiene false in
local notation "𝐏" => plusDataKit X (routeBlocks X) (routeBanks X)
set_option hygiene false in
local notation "𝐂" => concreteCat X
set_option hygiene false in
local notation "𝐋𝐠" => Record.discLeg (concreteCat X) K r

theorem plus_colours_perm (s : Bool) : wordPerm (𝐃𝐭).σ (lw (P := 𝐏) (colourPair 𝐂 s)) = 1 :=
  wordPerm_eq_one_of_trivial _ _ (by
    intro a ha
    simp only [lw, colourPair, List.map_cons, List.map_nil] at ha
    rcases List.mem_cons.mp ha with rfl | ha
    · exact plusSigma_colourLetter s true
    rcases List.mem_cons.mp ha with rfl | ha
    · exact plusSigma_colourLetter s false
    · exact absurd ha List.not_mem_nil)

theorem plus_bankCurrent_perm {N : ℕ} (hN : N ∈ (routeLetters X).bankLetterList) :
    wordPerm (𝐃𝐭).σ [(𝐏).X.letterOf (N, true)] = 1 :=
  wordPerm_eq_one_of_trivial _ _ (by
    intro a ha
    rcases List.mem_cons.mp ha with rfl | ha
    · exact plusSigma_bankCurrent X (routeTyping X) (kitExtra X (routeBlocks X) (routeBanks X)) hN true
    · exact absurd ha List.not_mem_nil)

theorem plus_typed_leg {i tR tL j k : ℕ} (he : r.exprs[i]? = some (.rotMap tR tL j k)) :
    ∀ jj o a, a ∈ (𝐂).letters →
      CExpr.Typed (𝐏).X ((𝐂).plusProgram r.program) (𝐋𝐠 i jj o a) [(𝐏).X.letterOf a] [(𝐏).X.letterOf a] :=
  typed_leg_of_legs (Cat := 𝐂) (ws := r.program) 𝐋𝐠 (discLeg_rotMap_eq 𝐂 K he)

set_option maxHeartbeats 4000000 in
/-- **An inclusion at a map of a rotated form**, of a wire spelled `(N, true)` into the colour wires, with two keys:
its keys fit, it has its words, it is right-linear, commutes with the left action and keeps the permutation of its
words, at the expansion. -/
theorem inclOcc_plus {i tR tL j k : ℕ} (he : r.exprs[i]? = some (.rotMap tR tL j k)) {ji : ℕ} (hji : ji < 2)
    {s : Bool} {c : Letter} {N : ℕ} {x : CExpr (𝐏).R.signature} (hw : (𝐂).wl c = [(N, true)])
    (hx : (𝐂).occAt r.program 𝐋𝐠 i ji ((𝐂).inclusion s c) ((𝐂).wl c) (colourPair 𝐂 s) = some x)
    (ks : List PlusVarKey) (hks : ks.length = 2) :
    KOk (𝐏).X ((𝐂).plusProgram r.program) x ks ∧
      Words (𝐏).X ((𝐂).plusProgram r.program) x [(𝐏).X.letterOf (N, true)] (lw (colourPair 𝐂 s)) ∧
      RLc 𝐃𝐭 (𝐏).X ((𝐂).plusProgram r.program) x ks ∧ LCc 𝐃𝐭 (𝐏).X ((𝐂).plusProgram r.program) x ks ∧
      UTc 𝐃𝐭 (𝐏).X ((𝐂).plusProgram r.program) x := by
  have hty := typed_occAt_inclusion (plus_typed_leg K he) hx
  rw [hw] at hty
  have hwd : Words (𝐏).X ((𝐂).plusProgram r.program) x [(𝐏).X.letterOf (N, true)] (lw (colourPair 𝐂 s)) :=
    words_of_typed (typed_congr hty rfl (colourPair_map s).symm)
  obtain ⟨kI, hkI, rfl⟩ := Option.map_eq_some_iff.mp hx
  have hb : c.1 ∈ (routeBanks X).banks s :=
    plusCatalogue_inclusion_bank X (routeBlocks X) (routeBanks X) (Option.isSome_iff_exists.mpr ⟨kI, hkI⟩)
  obtain ⟨-, hN⟩ := plus_wire_bank hb hw
  obtain ⟨κr, κo, rfl⟩ : ∃ a b, ks = [a, b] := by
    match ks, hks with
    | [a, b], _ => exact ⟨a, b, rfl⟩
  have hocc := plus_inclusion_occ hkI hw ((𝐂).plusProgram r.program) κo
  have hlegs := discLeg_rotMap_eq 𝐂 K he
  have h0 : ∀ a, 𝐋𝐠 i ji 0 a = .read ((𝐏).X.letterOf a) := fun a => by rw [hlegs]; simp [hji]
  have hid : ∀ o a, 1 ≤ o → 𝐋𝐠 i ji o a = .identity ((𝐂).leafAddr r.program a, false) := fun o a ho => by
    rw [hlegs]; simp; omega
  have hv : (𝐂).Listed (colourPair 𝐂 s) := by simp [colourPair]
  have e : (𝐂).wrapOcc r.program (𝐋𝐠 i ji) kI ((𝐂).wl c) (colourPair 𝐂 s) =
      (𝐂).wrapOcc r.program (𝐋𝐠 i ji) kI [(N, true)] (colourPair 𝐂 s) := by rw [hw]
  simp only [e] at hwd ⊢
  obtain ⟨hR, hL⟩ := inclPiece_ok (Dt := 𝐃𝐭) (plusPTData_readerLaws X (routeTyping X)
    (kitExtra X (routeBlocks X) (routeBanks X))) (𝐋𝐠 i ji) h0 hid kI (N, true) (colourPair 𝐂 s) hv κr κo hocc.1 hocc.2
  refine ⟨kOk_of_count ?_, hwd, hR, hL, UTc.of_words_perm hwd ((plus_bankCurrent_perm hN).trans
    (plus_colours_perm s).symm)⟩
  simp only [PlusCatalogue.wrapOcc, PlusCatalogue.readsAt, plusVarCount, h0, List.length_singleton,
    plusVarCount_readsAt_id (𝐂) r.program (𝐋𝐠 i ji) 1 _ hid]
  rfl

set_option maxHeartbeats 4000000 in
/-- **An adjoint of an inclusion at a map of a rotated form**, from the colour wires to a wire spelled `(N, true)`,
with one key: its keys fit, it has its words, it is right-linear, commutes with the left action and keeps the
permutation of its words, at the expansion. -/
theorem adjOcc_plus {i tR tL j k : ℕ} (he : r.exprs[i]? = some (.rotMap tR tL j k)) {ja : ℕ} (hja : 2 ≤ ja)
    {s : Bool} {c : Letter} {N : ℕ} {y : CExpr (𝐏).R.signature} (hw : (𝐂).wl c = [(N, true)])
    (hy : (𝐂).occAt r.program 𝐋𝐠 i ja ((𝐂).inclusionAdj s c) (colourPair 𝐂 s) ((𝐂).wl c) = some y)
    (ks : List PlusVarKey) (hks : ks.length = 1) :
    KOk (𝐏).X ((𝐂).plusProgram r.program) y ks ∧
      Words (𝐏).X ((𝐂).plusProgram r.program) y (lw (colourPair 𝐂 s)) [(𝐏).X.letterOf (N, true)] ∧
      RLc 𝐃𝐭 (𝐏).X ((𝐂).plusProgram r.program) y ks ∧ LCc 𝐃𝐭 (𝐏).X ((𝐂).plusProgram r.program) y ks ∧
      UTc 𝐃𝐭 (𝐏).X ((𝐂).plusProgram r.program) y := by
  have hty := typed_occAt_inclusionAdj (plus_typed_leg K he) hy
  rw [hw] at hty
  have hwd : Words (𝐏).X ((𝐂).plusProgram r.program) y (lw (colourPair 𝐂 s)) [(𝐏).X.letterOf (N, true)] :=
    words_of_typed (typed_congr hty (colourPair_map s).symm rfl)
  obtain ⟨kA, hkA, rfl⟩ := Option.map_eq_some_iff.mp hy
  have hb : c.1 ∈ (routeBanks X).banks s :=
    plusCatalogue_inclusionAdj_bank X (routeBlocks X) (routeBanks X) (Option.isSome_iff_exists.mpr ⟨kA, hkA⟩)
  obtain ⟨-, hN⟩ := plus_wire_bank hb hw
  obtain ⟨κ, rfl⟩ : ∃ a, ks = [a] := by
    match ks, hks with
    | [a], _ => exact ⟨a, rfl⟩
  have hocc := plus_inclusionAdj_occ hkA hw ((𝐂).plusProgram r.program) κ
  have hlegs := discLeg_rotMap_eq 𝐂 K he
  have hid : ∀ o a, 𝐋𝐠 i ja o a = .identity ((𝐂).leafAddr r.program a, false) := fun o a => by
    rw [hlegs]; simp; omega
  have hu : (𝐂).Listed (colourPair 𝐂 s) := by simp [colourPair]
  have hv : (𝐂).Listed ((𝐂).wl c) := fun a ha => (𝐂).wl_listed c a ha
  obtain ⟨hR, hL⟩ := adjPiece_ok (Dt := 𝐃𝐭) (plusPTData_readerLaws X (routeTyping X)
    (kitExtra X (routeBlocks X) (routeBanks X))).passLeft (𝐋𝐠 i ja) hid kA (colourPair 𝐂 s) ((𝐂).wl c) hu hv κ
    hocc.1 hocc.2
  refine ⟨kOk_of_count ?_, hwd, hR, hL, UTc.of_words_perm hwd ((plus_colours_perm s).trans
    (plus_bankCurrent_perm hN).symm)⟩
  simp only [PlusCatalogue.wrapOcc, plusVarCount,
    plusVarCount_readsAt_id (𝐂) r.program (𝐋𝐠 i ja) 0 _ (fun o a _ => hid o a),
    plusVarCount_readsAt_id (𝐂) r.program (𝐋𝐠 i ja) _ _ (fun o a _ => hid o a)]
  rfl

/-- Two fitting key lists of an expression that expands have the same length. -/
theorem length_eq_of_kOk {P : PlusData} {ws : WordProgram} {c : CExpr P.R.signature} {k₁ k₂ : List PlusVarKey}
    {U V : List (Fin P.R.letters)} (h₁ : KOk P.X ws c k₁) (h₂ : KOk P.X ws c k₂) (ht : CExpr.Typed P.X ws c U V) :
    k₁.length = k₂.length := by
  obtain ⟨E, ps, hE⟩ := ht
  rw [h₁ _ _ hE, h₂ _ _ hE]

/-- **The inclusion and the adjoint of a side read from its strings at a map of a rotated form** (`SideSpec`, the
inclusion at a counter below `2`, the adjoint at a counter from `2` on): with two keys, and with one key, their keys
fit (and every fitting list of keys has that length), they are right-linear, commute with the left action and keep
the permutation of their words, at the expansion. -/
theorem sidePieces_plus {i tR tL j k : ℕ} (he : r.exprs[i]? = some (.rotMap tR tL j k)) {K' : RecordKit} {ji ja : ℕ}
    (hji : ji < 2) (hja : 2 ≤ ja) {Yf uS uT : Word} {sp : RotSide 𝐏}
    (hS : SideSpec 𝐂 r.program 𝐋𝐠 K' i ji ja Yf uS uT (some sp)) :
    (∀ ks : List PlusVarKey, ks.length = 2 → KOk (𝐏).X ((𝐂).plusProgram r.program) sp.incl.expr ks ∧
        RLc 𝐃𝐭 (𝐏).X ((𝐂).plusProgram r.program) sp.incl.expr ks ∧
        LCc 𝐃𝐭 (𝐏).X ((𝐂).plusProgram r.program) sp.incl.expr ks) ∧
      (∀ ks : List PlusVarKey, KOk (𝐏).X ((𝐂).plusProgram r.program) sp.incl.expr ks → ks.length = 2) ∧
      UTc 𝐃𝐭 (𝐏).X ((𝐂).plusProgram r.program) sp.incl.expr ∧
      (∀ ks : List PlusVarKey, ks.length = 1 → KOk (𝐏).X ((𝐂).plusProgram r.program) sp.adj.expr ks ∧
        RLc 𝐃𝐭 (𝐏).X ((𝐂).plusProgram r.program) sp.adj.expr ks ∧
        LCc 𝐃𝐭 (𝐏).X ((𝐂).plusProgram r.program) sp.adj.expr ks) ∧
      (∀ ks : List PlusVarKey, KOk (𝐏).X ((𝐂).plusProgram r.program) sp.adj.expr ks → ks.length = 1) ∧
      UTc 𝐃𝐭 (𝐏).X ((𝐂).plusProgram r.program) sp.adj.expr := by
  obtain ⟨a, b, N, x, y, -, -, -, -, hwa, -, -, hwb, hx, hy, rfl⟩ := hS
  have hi := fun ks hks => inclOcc_plus K he hji hwa hx ks hks
  have ha := fun ks hks => adjOcc_plus K he hja hwb hy ks hks
  have tyx := typed_occAt_inclusion (plus_typed_leg K he) hx
  have tyy := typed_occAt_inclusionAdj (plus_typed_leg K he) hy
  have k2 := (hi [.occ 0 0, .occ 0 0] rfl).1
  have k1 := (ha [.occ 0 0] rfl).1
  refine ⟨fun ks hks => ⟨(hi ks hks).1, (hi ks hks).2.2.1, (hi ks hks).2.2.2.1⟩,
    fun ks h => (length_eq_of_kOk h k2 tyx), (hi [.occ 0 0, .occ 0 0] rfl).2.2.2.2,
    fun ks hks => ⟨(ha ks hks).1, (ha ks hks).2.2.1, (ha ks hks).2.2.2.1⟩,
    fun ks h => (length_eq_of_kOk h k1 tyy), (ha [.occ 0 0] rfl).2.2.2.2⟩

/-- **A seam at a map of a rotated form** (`seamAt`, the inclusion at a counter below `2`, the adjoint at a counter
from `2` on) is of the side `s`; with one key its adjoint, and with two keys its inclusion, have fitting keys, are
right-linear, commute with the left action and keep the permutation of their words; the adjoint goes from the colour
wires to the wire of the seam and the inclusion back, at the expansion. -/
theorem seamAt_plus {i tR tL j k : ℕ} (he : r.exprs[i]? = some (.rotMap tR tL j k)) (cands : Bool → List Letter)
    {ji ja : ℕ} (hji : ji < 2) (hja : 2 ≤ ja) {s : Bool} {M : ℕ} {sm : RotSide 𝐏}
    (h : seamAt 𝐂 r.program 𝐋𝐠 cands i ji ja s M = some sm) :
    sm.side = s ∧
      (∀ ks : List PlusVarKey, ks.length = 1 → KOk (𝐏).X ((𝐂).plusProgram r.program) sm.adj.expr ks ∧
        RLc 𝐃𝐭 (𝐏).X ((𝐂).plusProgram r.program) sm.adj.expr ks ∧
        LCc 𝐃𝐭 (𝐏).X ((𝐂).plusProgram r.program) sm.adj.expr ks) ∧
      UTc 𝐃𝐭 (𝐏).X ((𝐂).plusProgram r.program) sm.adj.expr ∧
      (∀ ks : List PlusVarKey, ks.length = 2 → KOk (𝐏).X ((𝐂).plusProgram r.program) sm.incl.expr ks ∧
        RLc 𝐃𝐭 (𝐏).X ((𝐂).plusProgram r.program) sm.incl.expr ks ∧
        LCc 𝐃𝐭 (𝐏).X ((𝐂).plusProgram r.program) sm.incl.expr ks) ∧
      UTc 𝐃𝐭 (𝐏).X ((𝐂).plusProgram r.program) sm.incl.expr ∧
      Words (𝐏).X ((𝐂).plusProgram r.program) sm.adj.expr (lw (colourPair 𝐂 s)) [(𝐏).X.letterOf (M, true)] ∧
      Words (𝐏).X ((𝐂).plusProgram r.program) sm.incl.expr [(𝐏).X.letterOf (M, true)] (lw (colourPair 𝐂 s)) := by
  simp only [seamAt, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
  obtain ⟨c, hc, a, ha, e, hE, rfl⟩ := h
  obtain ⟨⟨hw, -, -⟩, -⟩ := seamWire_spec 𝐂 hc
  have hA := fun ks hks => adjOcc_plus K he hja hw ha ks hks
  have hI := fun ks hks => inclOcc_plus K he hji hw hE ks hks
  exact ⟨rfl, fun ks hks => ⟨(hA ks hks).1, (hA ks hks).2.2.1, (hA ks hks).2.2.2.1⟩, (hA [.occ 0 0] rfl).2.2.2.2,
    fun ks hks => ⟨(hI ks hks).1, (hI ks hks).2.2.1, (hI ks hks).2.2.2.1⟩, (hI [.occ 0 0, .occ 0 0] rfl).2.2.2.2,
    (hA [.occ 0 0] rfl).2.1, (hI [.occ 0 0, .occ 0 0] rfl).2.1⟩

/-- **The seam of one side at a map of a rotated form**, read from `seamSide`: its pieces have fitting keys and pass
through a middle word, a side without a seam has no colour wires, and the seam commutes with the left action, keeps
the permutation of its words and is right-linear. -/
theorem seamSide_plus {i tR tL j k : ℕ} (he : r.exprs[i]? = some (.rotMap tR tL j k)) (cands : Bool → List Letter)
    {ji ja : ℕ} (hji : ji < 2) (hja : 2 ≤ ja) {m' : ℕ} {Dp : List (ℕ × Bool)} {o sS : Option (RotSide 𝐏)}
    (h : seamSide 𝐂 r.program 𝐋𝐠 cands i ji ja m' Dp o = some sS) (ka ki : List PlusVarKey) (hka : ka.length = 1)
    (hki : ki.length = 2) :
    (∀ sm, sS = some sm → KOk (𝐏).X ((𝐂).plusProgram r.program) sm.adj.expr ka ∧
        KOk (𝐏).X ((𝐂).plusProgram r.program) sm.incl.expr ki ∧
        ∃ W, Words (𝐏).X ((𝐂).plusProgram r.program) sm.adj.expr (lw (rotSideColours 𝐂 o)) W ∧
          Words (𝐏).X ((𝐂).plusProgram r.program) sm.incl.expr W (lw (rotSideColours 𝐂 o))) ∧
      (sS = none → rotSideColours 𝐂 o = []) ∧
      LCc 𝐃𝐭 (𝐏).X ((𝐂).plusProgram r.program) (sideSeamE (P := 𝐏) 𝐂 r.program sS) (sideSeamK ka ki sS) ∧
      UTc 𝐃𝐭 (𝐏).X ((𝐂).plusProgram r.program) (sideSeamE (P := 𝐏) 𝐂 r.program sS) ∧
      RLc 𝐃𝐭 (𝐏).X ((𝐂).plusProgram r.program) (sideSeamE (P := 𝐏) 𝐂 r.program sS) (sideSeamK ka ki sS) := by
  rcases o with _ | sp
  · simp only [seamSide, Option.some.injEq] at h
    subst h
    have hu := unitOn_wrapI (Dt := 𝐃𝐭) 𝐂 r.program (w := []) (by simp)
    exact ⟨fun sm hsm => absurd hsm (by simp), fun _ => rfl, hu.lcc, hu.utc, rLc_nil _⟩
  · obtain ⟨sm, rfl, hat⟩ := seamSide_some cands h
    obtain ⟨hside, hA, uA, hI, uI, wA, wI⟩ := seamAt_plus K he cands hji hja hat
    obtain ⟨kA, rA, lA⟩ := hA ka hka
    obtain ⟨kI, rI, lI⟩ := hI ki hki
    refine ⟨fun sm' hsm' => ?_, fun h' => absurd h' (by simp), LCc.comp lA lI kA, UTc.comp uA uI,
      RLc.comp rA rI kA⟩
    cases hsm'
    exact ⟨kA, kI, _, wA, wI⟩

/-- **The conditions at a seam at a map of a rotated form** (`SeamOK`), for a seam read from `seamSide` with the
counters of the two sides, and keys with one key at each adjoint and two at each inclusion, at the expansion. -/
theorem seamOK_plus {i tR tL j k : ℕ} (he : r.exprs[i]? = some (.rotMap tR tL j k)) (cands : Bool → List Letter)
    (oR oL : Option (RotSide 𝐏)) (kaR kiR kaL kiL : ℕ → List PlusVarKey)
    (hk : ∀ m, (kaR m).length = 1 ∧ (kiR m).length = 2 ∧ (kaL m).length = 1 ∧ (kiL m).length = 2)
    {m' : ℕ} {Dp : List (ℕ × Bool)} (e : Option (RotSide 𝐏) × Option (RotSide 𝐏))
    (hR : seamSide 𝐂 r.program 𝐋𝐠 cands i 0 3 m' Dp oR = some e.1)
    (hL : seamSide 𝐂 r.program 𝐋𝐠 cands i 1 2 m' Dp oL = some e.2) (m : ℕ) :
    SeamOK 𝐂 r.program 𝐃𝐭 oR oL kaR kiR kaL kiL e m := by
  obtain ⟨h1, h2, h3, h4⟩ := hk m
  obtain ⟨aR, nR, -, -, rR⟩ := seamSide_plus K he cands (by omega) (by omega) hR (kaR m) (kiR m) h1 h2
  obtain ⟨aL, nL, lL, uL, rL⟩ := seamSide_plus K he cands (by omega) (by omega) hL (kaL m) (kiL m) h3 h4
  exact ⟨aL, aR, nL, nR, lL, uL, rR, rL⟩

/-- **The conditions at all ports and seams of the wraps at a map of a rotated form** (`WrapsOK`), for the seams of
`seamsOf` past the ports `rotPorts c₁` of items that are nodes, under the hypotheses on the pieces, at the expansion. -/
theorem wrapsOK_plus {i tR tL j k : ℕ} (he : r.exprs[i]? = some (.rotMap tR tL j k)) {dimE : ℕ → ℕ}
    (hP : PieceHyps 𝐂 r.program dimE) (cands : Bool → List Letter) {c₁ : List Item}
    (hc : c₁.all (itemIsNode r.program) = true) (oR oL : Option (RotSide 𝐏))
    {ss : List (Option (RotSide 𝐏) × Option (RotSide 𝐏))}
    (hss : seamsOf 𝐂 r.program 𝐋𝐠 cands i oR oL (rotPorts 𝐂 r.program c₁) 1
      ((rotPorts 𝐂 r.program c₁).length - 1) = some ss)
    (kaR kiR kaL kiL : ℕ → List PlusVarKey)
    (hk : ∀ m, (kaR m).length = 1 ∧ (kiR m).length = 2 ∧ (kaL m).length = 1 ∧ (kiL m).length = 2) :
    WrapsOK 𝐂 r.program 𝐃𝐭 oR oL kaR kiR kaL kiL ss (rotPorts 𝐂 r.program c₁) 1 := by
  obtain ⟨hlen, hmem⟩ := seamsOf_spec cands _ _ ss hss
  refine wrapsOK_of_mem oR oL kaR kiR kaL kiL ss _ 1 (by omega) (fun qp hq => ?_) (fun e he' m => ?_)
  · exact rotPortOK_plus hP (portOK_rotPorts hP c₁ hc qp hq) oR oL
  · obtain ⟨m', hR, hL⟩ := hmem e he'
    exact seamOK_plus K he cands oR oL kaR kiR kaL kiL hk e hR hL m

/-- **The chain of the left side has its seams, with fitting keys** (`ChainSeams`, `ChainSeamKeys`), where the left
side is a map `β`, for the seams of `seamsOf`, with one key at each adjoint and two at each inclusion. -/
theorem chainL_plus {i tR tL j k : ℕ} (he : r.exprs[i]? = some (.rotMap tR tL j k)) (cands : Bool → List Letter)
    (c₁ : List Item) (oR oL : Option (RotSide 𝐏)) {ss : List (Option (RotSide 𝐏) × Option (RotSide 𝐏))}
    (hss : seamsOf 𝐂 r.program 𝐋𝐠 cands i oR oL (rotPorts 𝐂 r.program c₁) 1
      ((rotPorts 𝐂 r.program c₁).length - 1) = some ss)
    (ka ki : ℕ → List PlusVarKey) (hk : ∀ m, (ka m).length = 1 ∧ (ki m).length = 2) :
    ∀ sp, oL = some sp → ChainSeams (ss.map Prod.snd) (rotPorts 𝐂 r.program c₁) ∧
      ChainSeamKeys 𝐂 r.program ka ki (ss.map Prod.snd) (rotPorts 𝐂 r.program c₁) 1 := by
  rintro sp rfl
  obtain ⟨hlen, hmem⟩ := seamsOf_spec cands _ _ ss hss
  refine ⟨chainSeams_of _ _ (by simp only [List.length_map]; omega) (fun x hx => ?_),
    chainSeamKeys_of ka ki _ _ 1 (fun x hx sm hsm m => ?_)⟩
  · obtain ⟨e, he', rfl⟩ := List.mem_map.mp hx
    obtain ⟨m', -, hL⟩ := hmem e he'
    obtain ⟨sm, hsm, -⟩ := seamSide_some cands hL
    exact ⟨sm, hsm⟩
  · obtain ⟨e, he', rfl⟩ := List.mem_map.mp hx
    obtain ⟨m', -, hL⟩ := hmem e he'
    obtain ⟨sm', hsm', hat⟩ := seamSide_some cands hL
    rw [hsm] at hsm'
    cases hsm'
    obtain ⟨-, hA, -, hI, -⟩ := seamAt_plus K he cands (by omega) (by omega) hat
    exact ⟨(hA _ (hk m).1).1, (hI _ (hk m).2).1⟩

/-- **The chain of the right side has its seams, with fitting keys** (`ChainSeams`, `ChainSeamKeys`), where the right
side is a map `β`, for the seams of `seamsOf`, with one key at each adjoint and two at each inclusion. -/
theorem chainR_plus {i tR tL j k : ℕ} (he : r.exprs[i]? = some (.rotMap tR tL j k)) (cands : Bool → List Letter)
    (c₁ : List Item) (oR oL : Option (RotSide 𝐏)) {ss : List (Option (RotSide 𝐏) × Option (RotSide 𝐏))}
    (hss : seamsOf 𝐂 r.program 𝐋𝐠 cands i oR oL (rotPorts 𝐂 r.program c₁) 1
      ((rotPorts 𝐂 r.program c₁).length - 1) = some ss)
    (ka ki : ℕ → List PlusVarKey) (hk : ∀ m, (ka m).length = 1 ∧ (ki m).length = 2) :
    ∀ sp, oR = some sp → ChainSeams (ss.map Prod.fst) (rotPorts 𝐂 r.program c₁) ∧
      ChainSeamKeys 𝐂 r.program ka ki (ss.map Prod.fst) (rotPorts 𝐂 r.program c₁) 1 := by
  rintro sp rfl
  obtain ⟨hlen, hmem⟩ := seamsOf_spec cands _ _ ss hss
  refine ⟨chainSeams_of _ _ (by simp only [List.length_map]; omega) (fun x hx => ?_),
    chainSeamKeys_of ka ki _ _ 1 (fun x hx sm hsm m => ?_)⟩
  · obtain ⟨e, he', rfl⟩ := List.mem_map.mp hx
    obtain ⟨m', hR, -⟩ := hmem e he'
    obtain ⟨sm, hsm, -⟩ := seamSide_some cands hR
    exact ⟨sm, hsm⟩
  · obtain ⟨e, he', rfl⟩ := List.mem_map.mp hx
    obtain ⟨m', hR, -⟩ := hmem e he'
    obtain ⟨sm', hsm', hat⟩ := seamSide_some cands hR
    rw [hsm] at hsm'
    cases hsm'
    obtain ⟨-, hA, -, hI, -⟩ := seamAt_plus K he cands (by omega) (by omega) hat
    exact ⟨(hA _ (hk m).1).1, (hI _ (hk m).2).1⟩

end Plus

end SymPlGH.Paper.Section14Composite
