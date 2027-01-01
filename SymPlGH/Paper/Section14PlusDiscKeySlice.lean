module

public import SymPlGH.Paper.Section14PlusDiscNodeChildExact
public import SymPlGH.Paper.Section14PlusDiscFamilyVarBase
public import SymPlGH.Paper.Section14PlusDiscKeyTemplates
public import SymPlGH.Paper.Section14PlusPlaceCupInsert
public import SymPlGH.Paper.Section14PlusRootInduction
public import SymPlGH.Paper.Section14PlusDiscKindKeys

/-!
# The keys of the disc of the root at the place of a node (Section 14.10, Lemmas 14.36 and 14.47)

The keys of the disc of the root (`Record.discKeys'`) list its variables in the order of their coordinates. At the place
of a node in the disc of the root (`Record.DLinkDisc`), the variables of the disc of the node (after the cups placed
later, which have no variables) stand from the first variable of the place on, and their keys are the keys of the disc
of the node (`Record.keyPartsAt`). This is stated as `Record.DKeySlice` (and `DKeySliceL` for any list of keys, used for
the discs and legs of a construction (C1) and for a local tensor in its port), and it passes from the root
(`Record.dKeySlice_root`) to the children of a node at the places given by their insertion histories, one kind of node
at a time.

The first variable of a place depends only on its first leaf (`PosAt.vb_eq_of_leaf`), so a slice at a place holds for
every subterm standing there.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.Evaluation.Odd.Record SymPlGH.NativeOwner
open SymPlGH.Paper.Section14Composite SymPlGH.Paper.Decorations

theorem nVars_eq_plusVarCount {n : ℕ} {S : CouponSignature n} (c : CExpr S) : nVars c = plusVarCount c := by
  rw [nVars, varKinds_eq_map_plusVarLeaves, List.length_map, length_plusVarLeaves]

end SymPlGH.Paper.Section14Record

/-! ## Variables under cups -/

namespace SymPlGH.Paper.Section14Composite

open SymPlGH.Record.Direct SymPlGH SymPlGH.Evaluation.Odd.Record SymPlGH.NativeOwner
open SymPlGH.Paper.Section14Record

section Counts

variable {P : PlusData} {Cat : PlusCatalogue P} {ws : WordProgram}

local notation "𝐊" => plusKinds Cat ws
local notation "𝐅" δ:arg => flatten Cat ws (Disc.term 𝐊 δ)

/-- **Cups placed in a disc add no variable.** -/
theorem DiscInsAt.plusVarCount {d F : Disc Letter (Section14Composite.Piece P)} {σ : ℕ → ℕ}
    (h : DiscInsAt 𝐊 d F σ) : plusVarCount (𝐅 F) = plusVarCount (𝐅 d) := by
  induction h with
  | refl => rfl
  | cup n X _ _ _ _ ih => rw [Disc.plusVarCount_insertCup, ih]

theorem DiscInsE.plusVarCount {π : Type} {isDisc : π → Bool} {splitAt : ℕ → π → Option (π × π)}
    {cutAt : ℕ → ℕ → π → Option (π × π)} {d F : Disc Letter (Section14Composite.Piece P)}
    {E E' : List (List Step × List Letter × (List Step × ℕ × π))} {σ : ℕ → ℕ}
    (h : DiscInsE 𝐊 isDisc splitAt cutAt d E F E' σ) : plusVarCount (𝐅 F) = plusVarCount (𝐅 d) :=
  h.toAt.plusVarCount

/-- **A disc made of cups has no variable.** -/
theorem CupImg.plusVarCount {C : Disc Letter (Section14Composite.Piece P)} (h : CupImg 𝐊 C) :
    plusVarCount (𝐅 C) = 0 := by
  obtain ⟨X, τ, hX⟩ := h
  rw [hX.plusVarCount]
  simp [Disc.term]

/-- **The place of the inner disc of cups placed at the ends of the front**: the leaf at the path, the same first
variable (the cups around have no variable). -/
theorem EndWrap.posAt_inner {c : CExpr P.R.signature} {G F : Disc Letter (Section14Composite.Piece P)}
    {Wp : List Step} {s : ℕ → ℕ} (hw : EndWrap 𝐊 G F Wp s) :
    ∀ o i v, PosAt c (𝐅 F) o i v → ∃ i', PosAt c (𝐅 G) (compressedBase (𝐅 F) Wp o) i' v := by
  induction hw with
  | refl => intro o i v h; exact ⟨i, by simpa [compressedBase] using h⟩
  | @left F Wp s p C _ hC ih =>
      intro o i v h
      simp only [Disc.term, Body.term, flatten] at h
      have h2 := h.tens_r.tens_l
      rw [nVars_eq_plusVarCount, hC.plusVarCount, Nat.add_zero] at h2
      obtain ⟨i', h'⟩ := ih _ _ _ h2
      exact ⟨i', by simpa [Disc.term, Body.term, flatten, compressedBase] using h'⟩
  | @right F Wp s p C _ hC ih =>
      intro o i v h
      simp only [Disc.term, Body.term, flatten] at h
      obtain ⟨i', h'⟩ := ih _ _ _ h.tens_l
      exact ⟨i', by simpa [Disc.term, Body.term, flatten, compressedBase] using h'⟩

end Counts

end SymPlGH.Paper.Section14Composite

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.Evaluation.Odd.Record SymPlGH.NativeOwner
open SymPlGH.Paper.Section14Composite SymPlGH.Paper.Decorations

/-! ## The keys of the nodes and the slices of the keys of the root -/

variable {P : PlusData} (Cat : PlusCatalogue P) (K : RecordKit) (cands : Bool → List Letter) (r : Record)
  (rotD : ℕ → ℕ → ℕ → ℕ → ℕ → List PlusVarKey → List PlusVarKey)
  (Δr : Disc Letter (Section14Composite.Piece P))

set_option quotPrecheck false
set_option hygiene false

local notation "𝐊" => plusKinds Cat r.program
local notation "𝐥" => Record.discLeg Cat K r
local notation "𝐜𝐃" => flatten Cat r.program (Δr.term (𝐊))
local notation "𝐅" δ:arg => flatten Cat r.program (Disc.term 𝐊 δ)

/-- **The keys of the parts of the node `i`** of the family with seams. -/
def Record.keyPartsAt (i : ℕ) : KeyParts :=
  (discKeysFrom Cat r.program (Record.discLeg Cat K r) K (r.exprLegs K) rotD (Record.partsEnv' Cat K cands r) 0 []
    r.exprs).getD i ⟨[], [], []⟩

local notation "𝐤𝐩" => Record.keyPartsAt Cat K cands r rotD
local notation "𝐤𝐃" => Record.discKeys' Cat K cands r rotD r.rootNode

/-- **The keys of the disc of the root from the first variable of the place at the path `Pth` on are `ks`**, at every
subterm standing at that place. -/
def Record.DKeySliceL (ks : List PlusVarKey) (Pth : List Step) : Prop :=
  ∀ (e : CExpr P.R.signature) (iD vbD : ℕ), PosAt (𝐜𝐃) e (compressedBase (𝐜𝐃) Pth 0) iD vbD →
    ∀ m < ks.length, (𝐤𝐃)[vbD + m]? = ks[m]?

/-- **The keys of the disc of the node `i` at the place at the path `Pth`.** -/
def Record.DKeySlice (i : ℕ) (Pth : List Step) : Prop :=
  Record.DKeySliceL Cat K cands r rotD Δr (𝐤𝐩 i).disc Pth

/-- **The keys of the discs and legs of the construction (C1) of the node `i` at the place at the path `Pth`.** -/
def Record.DKeySliceBody (i : ℕ) (Pth : List Step) : Prop :=
  Record.DKeySliceL Cat K cands r rotD Δr (𝐤𝐩 i).body Pth

/-- **The keys of the local tensor in its port of the node `i` at the place at the path `Pth`.** -/
def Record.DKeySlicePort (i : ℕ) (Pth : List Step) : Prop :=
  Record.DKeySliceL Cat K cands r rotD Δr (𝐤𝐩 i).port Pth

variable {Cat K cands r rotD Δr}

theorem Record.discKeys'_eq_keyPartsAt (root : ℕ) :
    Record.discKeys' Cat K cands r rotD root = (𝐤𝐩 root).disc := rfl

/-- **The keys of a node** are those of its kind, given the keys of the earlier nodes. -/
theorem Record.keyPartsAt_eq {i : ℕ} {e : ENode} (he : r.exprs[i]? = some e) :
    𝐤𝐩 i = nodeDiscKeys Cat r.program (Record.discLeg Cat K r) K (r.exprLegs K) rotD (Record.partsEnv' Cat K cands r)
      (fun j => if j < i then 𝐤𝐩 j else ⟨[], [], []⟩) i e := by
  obtain ⟨hi, he'⟩ := List.getElem?_eq_some_iff.mp he
  have h := discKeysFrom_getD_at Cat r.program (Record.discLeg Cat K r) K (r.exprLegs K) rotD
    (Record.partsEnv' Cat K cands r) [] r.exprs i hi
  simp only [List.length_nil, Nat.zero_add] at h
  rw [← he']
  exact h

/-- **The parts of every node of the family with seams are keyed by their keys**, where the maps of rotated forms are
keyed by `rotD`. -/
theorem Record.partsKeyed_keyPartsAt (hrot : RotDiscLeavesOK' Cat K cands r rotD) (j : ℕ) :
    PartsKeyed Cat K r (Record.discLeg Cat K r) (Record.partsEnv' Cat K cands r j) (𝐤𝐩 j) := by
  have hnone : ∀ i tR tL j k, rotMapDisc' Cat r.program (Record.discLeg Cat K r) cands K (r.exprLegs K) none i tR tL
      j k = none := fun _ _ _ _ _ => rfl
  have hK := partsKeyed_partsFromBy (Record.gapPlan Cat K r)
    (fun env i e => nodePartsWith Cat r.program (Record.discLeg Cat K r) K (r.exprLegs K) (Record.gapPlan Cat K r)
      (rotMapDisc' Cat r.program (Record.discLeg Cat K r) cands K (r.exprLegs K)) env i e)
    (rotMapDisc' Cat r.program (Record.discLeg Cat K r) cands K (r.exprLegs K)) rotD
    (fun env i e he => nodePartsWith_of_ne Cat r.program _ K (r.exprLegs K) _ _ env i e he)
    (fun env i tR tL j k => by
      rw [nodePartsWith_rotMap]
      cases rotMapDisc' Cat r.program (Record.discLeg Cat K r) cands K (r.exprLegs K) (env j).disc i tR tL j k <;> rfl)
    hnone hrot _ r.exprs 0 [] [] rfl rfl rfl rfl (fun j => by simpa using partsKeyed_none _) j
  rw [← partsFromWith_eq_partsFromBy] at hK
  exact hK

/-- **The number of variables of the disc of a node is the number of its keys.** -/
theorem Record.plusVarCount_disc (hrot : RotDiscLeavesOK' Cat K cands r rotD) {j : ℕ}
    {Δ : Disc Letter (Section14Composite.Piece P)} (hΔ : (Record.partsEnv' Cat K cands r j).disc = some Δ) :
    plusVarCount (𝐅 Δ) = (𝐤𝐩 j).disc.length := by
  rw [← length_plusVarLeaves]
  exact ((Record.partsKeyed_keyPartsAt hrot j).1 Δ hΔ).length_eq.symm

/-- **The number of variables of the discs and legs of the construction (C1) of a node is the number of its keys.** -/
theorem Record.plusVarCount_body (hrot : RotDiscLeavesOK' Cat K cands r rotD) {j : ℕ}
    {b : Body Letter (Section14Composite.Piece P)} (hb : (Record.partsEnv' Cat K cands r j).body = some b) :
    plusVarCount (flatten Cat r.program (b.term 𝐊)) = (𝐤𝐩 j).body.length := by
  rw [← length_plusVarLeaves]
  exact ((Record.partsKeyed_keyPartsAt hrot j).2.1 b hb).length_eq.symm

/-- **The number of variables of the local tensor in its port of a node is the number of its keys.** -/
theorem Record.plusVarCount_port (hrot : RotDiscLeavesOK' Cat K cands r rotD) {j : ℕ}
    {t : Term Letter (Section14Composite.Piece P)} (ht : (Record.partsEnv' Cat K cands r j).port = some t) :
    plusVarCount (flatten Cat r.program t) = (𝐤𝐩 j).port.length := by
  rw [← length_plusVarLeaves]
  exact ((Record.partsKeyed_keyPartsAt hrot j).2.2 t ht).length_eq.symm

/-- **The number of variables of the disc of a node at its place**, after the cups placed later, is the number of the
keys of its disc. -/
theorem Record.plusVarCount_dLink (hrot : RotDiscLeavesOK' Cat K cands r rotD) {ext : ExtLetterEs} {a oa : ℕ}
    {p : List Step} {Fa : Disc Letter (Section14Composite.Piece P)} {τ : ℕ → ℕ} {Ea : List LetterEntry}
    (h : Record.DLinkDisc Cat K r (Record.discLeg Cat K r) cands ext Δr a oa p Fa τ Ea) :
    nVars (𝐅 Fa) = (𝐤𝐩 a).disc.length := by
  obtain ⟨Δ, hΔ, -, hh, -⟩ := h
  rw [nVars_eq_plusVarCount, hh.plusVarCount]
  exact Record.plusVarCount_disc hrot hΔ

/-! ## Slices at a place -/

/-- **A slice from one subterm standing at the place**: the first variable of a place depends on its first leaf only. -/
theorem Record.dKeySliceL_of_ref {ks : List PlusVarKey} {Pth : List Step} {e0 : CExpr P.R.signature} {i0 v0 : ℕ}
    (h0 : PosAt (𝐜𝐃) e0 (compressedBase (𝐜𝐃) Pth 0) i0 v0) (hk : ∀ m < ks.length, (𝐤𝐃)[v0 + m]? = ks[m]?) :
    Record.DKeySliceL Cat K cands r rotD Δr ks Pth := by
  intro e iD vbD h m hm
  rw [h.vb_eq_of_leaf h0 rfl]
  exact hk m hm

/-- **The root**: the keys of the disc of the root are those of the root node at the empty path. -/
theorem Record.dKeySlice_root : Record.DKeySlice Cat K cands r rotD Δr r.rootNode [] := by
  refine Record.dKeySliceL_of_ref (e0 := 𝐜𝐃) (i0 := 0) (v0 := 0) (by simpa [compressedBase] using PosAt.refl)
    fun m _ => ?_
  rw [Nat.zero_add]
  rfl

/-- The slice of a list and a prefix of it. -/
theorem Record.dKeySliceL_append_left {ks ks' : List PlusVarKey} {Pth : List Step}
    (h : Record.DKeySliceL Cat K cands r rotD Δr (ks ++ ks') Pth) : Record.DKeySliceL Cat K cands r rotD Δr ks Pth := by
  intro e iD vbD hp m hm
  rw [h e iD vbD hp m (by simp; omega), List.getElem?_append_left hm]

theorem Record.dKeySliceL_congr {ks ks' : List PlusVarKey} {Pth : List Step} (hk : ks = ks')
    (h : Record.DKeySliceL Cat K cands r rotD Δr ks Pth) : Record.DKeySliceL Cat K cands r rotD Δr ks' Pth :=
  hk ▸ h

variable {ext : ExtLetterEs}

/-- **The place of the disc of a node inside the cups placed at the ends of its front**: a subterm at the place of the
disc, and the inner disc at the path followed by the path of the cups, with the same first variable. -/
theorem Record.dLink_ref {Pth : List Step} {F G : Disc Letter (Section14Composite.Piece P)} {Wp : List Step}
    {s : ℕ → ℕ} (hF : FamDiscAt Δr Pth F) (hw : EndWrap 𝐊 G F Wp s) :
    ∃ i0 v0 i1, PosAt (𝐜𝐃) (𝐅 F) (compressedBase (𝐜𝐃) Pth 0) i0 v0 ∧
      PosAt (𝐜𝐃) (𝐅 G) (compressedBase (𝐜𝐃) (Pth ++ Wp) 0) i1 v0 ∧
      compressedSub (𝐜𝐃) (Pth ++ Wp) = some (𝐅 G) := by
  have hs : compressedSub (𝐜𝐃) Pth = some (𝐅 F) :=
    compressedSub_flatten (Cat := Cat) (ws := r.program) (FamDiscAt.sub hF)
  obtain ⟨i0, v0, h0⟩ := posAt_of_compressedSub hs
  obtain ⟨i1, h1⟩ := hw.posAt_inner _ _ _ h0
  have hsG : compressedSub (𝐜𝐃) (Pth ++ Wp) = some (𝐅 G) := by
    rw [compressedSub_append_bind, hs]; exact EndWrap.sub hw
  refine ⟨i0, v0, i1, h0, ?_, hsG⟩
  rw [compressedBase_append_of _ _ _ _ _ hs]
  exact h1

/-- The first leaf of a path past the inner disc. -/
theorem Record.compressedBase_past {Pth Wp q : List Step} {G : Disc Letter (Section14Composite.Piece P)}
    (hsG : compressedSub (𝐜𝐃) (Pth ++ Wp) = some (𝐅 G)) :
    compressedBase (𝐜𝐃) (Pth ++ Wp ++ q) 0 = compressedBase (𝐅 G) q (compressedBase (𝐜𝐃) (Pth ++ Wp) 0) :=
  compressedBase_append_of _ _ _ _ _ hsG

/-! ## The children of the nodes -/

set_option maxHeartbeats 800000 in
/-- The children of a juxtaposition or a tensor of maps come before it. -/
theorem Record.lt_of_two_disc {i a b : ℕ} {Δ : Disc Letter (Section14Composite.Piece P)}
    (hΔ : (Record.partsEnv' Cat K cands r i).disc = some Δ)
    (he : r.exprs[i]? = some (.juxt a b) ∨ r.exprs[i]? = some (.mtensor a b)) : a < i ∧ b < i := by
  have hi : i < r.exprs.length := by
    rcases he with he | he <;> exact (List.getElem?_eq_some_iff.mp he).1
  have hP := partsAt'_eq_env Cat (Record.discLeg Cat K r) cands K r i hi
  change (Record.partsAt' Cat (Record.discLeg Cat K r) cands K r i).disc = some Δ at hΔ
  rw [hP] at hΔ
  rcases he with he | he <;>
  · rw [(List.getElem?_eq_some_iff.mp he).2,
      nodePartsWith_of_ne _ _ _ _ _ _ _ _ _ _ (by intro _ _ _ _ h; cases h)] at hΔ
    simp only [nodeParts, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hΔ
    obtain ⟨da, hda, db, hdb, -⟩ := hΔ
    exact ⟨(envParts'_disc Cat _ cands K r hda).1, (envParts'_disc Cat _ cands K r hdb).1⟩

/-- **The keys at the children of a juxtaposition or a tensor of maps**: at the places of the discs of the children
after the cups placed later, inside the cups placed at the ends of the front of the node, the keys of the disc of the
root are those of the discs of the children. -/
theorem Record.dKeySlice_two_of {i o a b : ℕ} (hrot : RotDiscLeavesOK' Cat K cands r rotD)
    (he : r.exprs[i]? = some (.juxt a b) ∨ r.exprs[i]? = some (.mtensor a b))
    (hkeys : ∀ env : ℕ → KeyParts, (nodeDiscKeys Cat r.program (Record.discLeg Cat K r) K (r.exprLegs K) rotD
      (Record.partsEnv' Cat K cands r) env i (r.exprs.getD i (.cup 0))).disc = (env a).disc ++ (env b).disc)
    {Pth : List Step} {F : Disc Letter (Section14Composite.Piece P)} {σ : ℕ → ℕ} {E' : List LetterEntry}
    (hlink : Record.DLinkDisc Cat K r (Record.discLeg Cat K r) cands ext Δr i o Pth F σ E')
    (hs : Record.DKeySlice Cat K cands r rotD Δr i Pth)
    {G : Disc Letter (Section14Composite.Piece P)} {Wp : List Step} {s : ℕ → ℕ} {q : List Letter}
    {Fa Fb : Disc Letter (Section14Composite.Piece P)} (hw : EndWrap 𝐊 G F Wp s)
    (hG : G = .local q none (.disc Fa (.disc Fb .nil))) {oa ob : ℕ} {τa τb : ℕ → ℕ} {Ea Eb : List LetterEntry}
    (hla : Record.DLinkDisc Cat K r (Record.discLeg Cat K r) cands ext Δr a oa (Pth ++ Wp ++ [Step.tens_l]) Fa τa Ea)
    (_hlb : Record.DLinkDisc Cat K r (Record.discLeg Cat K r) cands ext Δr b ob
      (Pth ++ Wp ++ [Step.tens_r, Step.tens_l]) Fb τb Eb) :
    Record.DKeySlice Cat K cands r rotD Δr a (Pth ++ Wp ++ [Step.tens_l]) ∧
      Record.DKeySlice Cat K cands r rotD Δr b (Pth ++ Wp ++ [Step.tens_r, Step.tens_l]) := by
  obtain ⟨Δi, hΔi, hF, -, -⟩ := hlink
  obtain ⟨ha, hb⟩ := Record.lt_of_two_disc hΔi he
  have hi : r.exprs[i]? = some (r.exprs.getD i (.cup 0)) := by
    rcases he with he | he <;> simp [List.getD_eq_getElem?_getD, he]
  have hK : (𝐤𝐩 i).disc = (𝐤𝐩 a).disc ++ (𝐤𝐩 b).disc := by
    rw [Record.keyPartsAt_eq hi, hkeys]; simp [ha, hb]
  obtain ⟨i0, v0, i1, h0, h1, hsG⟩ := Record.dLink_ref hF hw
  subst hG
  simp only [Disc.term, Body.term, flatten] at h1
  have hva := Record.plusVarCount_dLink hrot hla
  refine ⟨Record.dKeySliceL_of_ref (e0 := 𝐅 Fa) (i0 := i1) (v0 := v0) ?_ fun m hm => ?_,
    Record.dKeySliceL_of_ref (e0 := 𝐅 Fb) (i0 := i1 + nComp (𝐅 Fa)) (v0 := v0 + nVars (𝐅 Fa)) ?_ fun m hm => ?_⟩
  · rw [Record.compressedBase_past hsG]
    simpa [Disc.term, Body.term, flatten, compressedBase] using h1.tens_l
  · rw [hs _ _ _ h0 m (by rw [hK, List.length_append]; omega), hK, List.getElem?_append_left hm]
  · rw [Record.compressedBase_past hsG]
    simpa [Disc.term, Body.term, flatten, compressedBase] using h1.tens_r.tens_l
  · rw [hva, Nat.add_assoc, hs _ _ _ h0 _ (by rw [hK, List.length_append]; omega), hK,
      List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]

end SymPlGH.Paper.Section14Record
