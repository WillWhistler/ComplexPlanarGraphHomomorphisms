module

public import SymPlGH.Paper.Section14PlusDiscRotChildOut
public import SymPlGH.Paper.Section14PlusRotOneCodes
public import SymPlGH.Paper.Section14PlusRotSeamDLeaves
public import SymPlGH.Paper.Section14PlusDiscKindKeys

/-!
# The unit labels of the inserted prefix of the disc of a map of a rotated form (Section 14.10, Lemma 14.47)

In the disc with the seams of a map of a rotated form, the variables before those of the disc of the map of the form
are keyed by the inclusions of the sides, the seams and the adjoints of the inclusions (`rotDiscKeysS`): no key of a
local tensor of a node (`.occ`) occurs there (`rotDiscKeysS_split`). A variable leaf there which is a local tensor is
therefore keyed as a local tensor of the map of a rotated form (`rotPrefix_occ_key`), and at the root these variables
carry the label `1` (`rotOne_tuple`). So the occurrences of the inserted prefix read the unit label
(`rotTopLabels_nodeKeys`, `rotTopLabels_root`).
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Paper.Section14Composite SymPlGH.Evaluation.Odd.Record

/-! ## Keys that are no local tensor of a node -/

/-- A key that is not the key of a local tensor of a node. -/
def NotOccKey (key : PlusVarKey) : Prop := ∀ a b, key ≠ .occ a b

section Keys

variable {P : PlusData} (Cat : PlusCatalogue P) (ws : WordProgram)
  (leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature) (K : RecordKit) (legs : ℕ → Option (List Item × List Item))

theorem rotLegKeysAt_notOcc (i j : ℕ) : ∀ (off : ℕ) (w : Word), ∀ key ∈ rotLegKeysAt leg i j off w, NotOccKey key
  | _, [] => by simp [rotLegKeysAt]
  | off, a :: rest => by
      intro key hk
      simp only [rotLegKeysAt, List.mem_append, List.mem_map, List.mem_range] at hk
      rcases hk with ⟨t, -, rfl⟩ | hk
      · intro a b h; cases h
      · exact rotLegKeysAt_notOcc i j (off + 1) rest key hk

theorem rotOccKeys_notOcc (i j : ℕ) (u v : Word) : ∀ key ∈ rotOccKeys leg i j u v, NotOccKey key := by
  intro key hk
  simp only [rotOccKeys, List.mem_append, List.mem_singleton] at hk
  rcases hk with (hk | rfl) | hk
  · exact rotLegKeysAt_notOcc leg i j 0 u key hk
  · intro a b h; cases h
  · exact rotLegKeysAt_notOcc leg i j u.length v key hk

theorem rotSideInclKeys_notOcc (i j : ℕ) (s : Bool) (n : ℕ) :
    ∀ (o : Option (RotSide P)), ∀ key ∈ rotSideInclKeys leg i j s n o, NotOccKey key
  | none => by simp [rotSideInclKeys]
  | some sp => by
      intro key hk
      simp only [rotSideInclKeys, List.mem_map] at hk
      obtain ⟨k0, hk0, rfl⟩ := hk
      have h0 := rotOccKeys_notOcc leg i j sp.incl.src sp.incl.tgt k0 hk0
      unfold rotInclKey
      split
      · split_ifs
        · intro a b h; cases h
        · intro a b h; cases h
      · exact h0

theorem rotSideAdjKeys_notOcc (i j : ℕ) :
    ∀ (o : Option (RotSide P)), ∀ key ∈ rotSideAdjKeys leg i j o, NotOccKey key
  | none => by simp [rotSideAdjKeys]
  | some sp => rotOccKeys_notOcc leg i j sp.adj.src sp.adj.tgt

theorem seamKeys_notOcc (i : ℕ) (s : Bool) (m jA jI : ℕ) : ∀ key ∈ seamKeys i s m jA jI, NotOccKey key := by
  intro key hk
  simp only [seamKeys, List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl <;> (intro a b h; cases h)

/-- **The keys of the map of a rotated form in the disc with the seams**: none, or keys that are no local tensor of a
node followed by the keys of the disc of the map of the form. -/
theorem rotDiscKeysS_split (jA jI : Bool → ℕ → ℕ) (i tR tL j k : ℕ) (dk : List PlusVarKey) :
    rotDiscKeysS Cat ws leg K legs jA jI i tR tL j k dk = [] ∨
      ∃ pre, rotDiscKeysS Cat ws leg K legs jA jI i tR tL j k dk = pre ++ dk ∧ ∀ key ∈ pre, NotOccKey key := by
  unfold rotDiscKeysS
  split
  · split
    · split
      · split
        · rename_i oR oL _ _
          right
          refine ⟨_, rfl, ?_⟩
          intro key hk
          simp only [List.mem_append, List.mem_flatMap] at hk
          rcases hk with (((h | h) | ⟨sm, -, h⟩) | h) | h
          · exact rotSideInclKeys_notOcc leg i 0 true _ oR key h
          · exact rotSideInclKeys_notOcc leg i 1 false _ oL key h
          · exact seamKeys_notOcc i sm.1 sm.2 _ _ key h
          · exact rotSideAdjKeys_notOcc leg i 2 oL key h
          · exact rotSideAdjKeys_notOcc leg i 3 oR key h
        · exact Or.inl rfl
      · exact Or.inl rfl
    · exact Or.inl rfl
  · exact Or.inl rfl

end Keys

/-! ## Variable leaves -/

section Leaves

variable {n : ℕ} {S : CouponSignature n}

/-- The variable leaves are local tensors, readers and selections of one letter. -/
theorem plusVarLeaves_shape : ∀ (c : CExpr S) (x : CExpr S), x ∈ plusVarLeaves c →
    (∃ k, x = .occ k) ∨ (∃ a, x = .read a) ∨ (∃ a, x = .select [a])
  | .occ k, x, h => by simp only [plusVarLeaves, List.mem_singleton] at h; exact Or.inl ⟨k, h⟩
  | .read a, x, h => by simp only [plusVarLeaves, List.mem_singleton] at h; exact Or.inr (Or.inl ⟨a, h⟩)
  | .select ls, x, h => by
      simp only [plusVarLeaves, List.mem_map] at h
      obtain ⟨a, -, rfl⟩ := h
      exact Or.inr (Or.inr ⟨a, rfl⟩)
  | .table _ _ _, x, h => by simp [plusVarLeaves] at h
  | .identity _, x, h => by simp [plusVarLeaves] at h
  | .cup _, x, h => by simp [plusVarLeaves] at h
  | .cap _, x, h => by simp [plusVarLeaves] at h
  | .comp f g, x, h => by
      rcases List.mem_append.mp h with h | h
      · exact plusVarLeaves_shape f x h
      · exact plusVarLeaves_shape g x h
  | .tensor f g, x, h => by
      rcases List.mem_append.mp h with h | h
      · exact plusVarLeaves_shape f x h
      · exact plusVarLeaves_shape g x h

/-- **A variable of the kind of a local tensor is a local tensor.** -/
theorem occ_of_varKinds {c : CExpr S} {j : ℕ} (h : (CExpr.varKinds c)[j]? = some none) :
    ∃ k, (plusVarLeaves c)[j]? = some (.occ k) := by
  rw [varKinds_eq_map_plusVarLeaves, List.getElem?_map] at h
  cases hx : (plusVarLeaves c)[j]? with
  | none => rw [hx] at h; cases h
  | some x =>
      rw [hx] at h
      have hm : x ∈ plusVarLeaves c := List.mem_of_getElem? hx
      rcases plusVarLeaves_shape c x hm with ⟨k, rfl⟩ | ⟨a, rfl⟩ | ⟨a, rfl⟩
      · exact ⟨k, rfl⟩
      · simp [leafVarKind] at h
      · simp [leafVarKind] at h

end Leaves

/-! ## The prefix of the disc of a map of a rotated form -/

section Node

variable {P : PlusData} (Cat : PlusCatalogue P) (K : RecordKit) (r : Record)

/-- The legs of the discs have no local tensor among their variable leaves. -/
theorem discLeg_no_occ (i j o : ℕ) (a : Letter) (k : Fin P.R.signature.coupons) :
    CExpr.occ k ∉ plusVarLeaves (Record.discLeg Cat K r i j o a) := by
  unfold Record.discLeg PlusCatalogue.stdLegS PlusCatalogue.stdLeg
  split_ifs <;> simp [plusVarLeaves]

/-- **A local tensor keyed by a key that is no local tensor of a node is keyed as a local tensor of a map of a rotated
form.** -/
theorem keyLeaf_occ {key : PlusVarKey} {k : Fin P.R.signature.coupons}
    (h : KeyLeaf Cat K r (Record.discLeg Cat K r) key (.occ k)) (hn : NotOccKey key) :
    ∃ i j, key = .rot i j none := by
  cases key with
  | occ a b => exact absurd rfl (hn a b)
  | leg i j o t =>
      obtain ⟨u, v, a, -, -, hx⟩ := h
      exact absurd hx (discLeg_no_occ Cat K r i j o a k)
  | trans i s m =>
      obtain ⟨b, hb, -⟩ := h
      cases hb
  | transport i =>
      obtain ⟨b, hb, -⟩ := h
      cases hb
  | rot i j o =>
      cases o with
      | none => exact ⟨i, j, rfl⟩
      | some oo =>
          obtain ⟨a, hx, -⟩ := h
          exact absurd hx (discLeg_no_occ Cat K r i j oo.1 a k)

set_option quotPrecheck false
set_option hygiene false

local notation "𝐊𝐒" => rotDiscKeysS Cat r.program (Record.discLeg Cat K r) K (r.exprLegs K) seamCtrA seamCtrI
local notation "𝐅" Δ:arg => flatten Cat r.program (Disc.term (plusKinds Cat r.program) Δ)

/-- **The local tensors of the inserted prefix are keyed as local tensors of the map of a rotated form**: in the disc
with the seams of the map of a rotated form at the node `i`, every variable before those of the disc of the map of the
form whose kind is that of a local tensor has a key `.rot i' j' none`. -/
theorem rotPrefix_occ_key (cands : Bool → List Letter) {i tR tL j k : ℕ}
    {Δj Δ : Disc Letter (Section14Composite.Piece P)} {ksJ : List PlusVarKey}
    (hi : r.exprs.getD i (.cup 0) = .rotMap tR tL j k) (hJ : Keyed Cat K r (Record.discLeg Cat K r) (𝐅 Δj) ksJ)
    (hΔ : rotMapDisc' Cat r.program (Record.discLeg Cat K r) cands K (r.exprLegs K) (some Δj) i tR tL j k = some Δ)
    {m : ℕ} (hm : m < (𝐊𝐒 i tR tL j k ksJ).length - ksJ.length) (hk : (CExpr.varKinds (𝐅 Δ))[m]? = some none) :
    ∃ i' j', (𝐊𝐒 i tR tL j k ksJ)[m]? = some (.rot i' j' none) := by
  have hK := rotDiscKeysS_ok' Cat K r cands i tR tL j k Δj Δ ksJ hi hJ hΔ
  obtain ⟨kk, hkk⟩ := occ_of_varKinds hk
  rcases rotDiscKeysS_split Cat r.program (Record.discLeg Cat K r) K (r.exprLegs K) seamCtrA seamCtrI
    i tR tL j k ksJ with h0 | ⟨pre, hpre, hno⟩
  · rw [h0] at hm; simp at hm
  · rw [hpre, List.length_append, Nat.add_sub_cancel] at hm
    have hget : (𝐊𝐒 i tR tL j k ksJ)[m]? = some pre[m] := by
      rw [hpre, List.getElem?_append_left hm, List.getElem?_eq_getElem hm]
    have hleaf := hK.2 m pre[m] (.occ kk) hget hkk
    obtain ⟨i', j', he⟩ := keyLeaf_occ Cat K r hleaf (hno _ (List.getElem_mem hm))
    exact ⟨i', j', by rw [hget, he]⟩

variable {RT : RecordDatum P.L} {d : ℕ} {code : RT.Perms ↪ Fin d}

/-- **The occurrences of the inserted prefix read the unit label, at keys of a text**: if the keys `kD` of a text
carry the keys of the disc of the map of a rotated form from the variable `vbD` on, and the labels `cz` of the text
are the code of `1` at every key `.rot i' j' none`, the occurrences before the variables of the disc of the map of the
form read the unit label. -/
theorem rotTopLabels_nodeKeys (cands : Bool → List Letter) {i tR tL j k : ℕ}
    {Δj Δ : Disc Letter (Section14Composite.Piece P)} {ksJ : List PlusVarKey}
    (hi : r.exprs.getD i (.cup 0) = .rotMap tR tL j k) (hJ : Keyed Cat K r (Record.discLeg Cat K r) (𝐅 Δj) ksJ)
    (hΔ : rotMapDisc' Cat r.program (Record.discLeg Cat K r) cands K (r.exprLegs K) (some Δj) i tR tL j k = some Δ)
    (kD : List PlusVarKey) {N : ℕ} (cz : Fin N → Fin d) (hN : kD.length ≤ N) (vbD : ℕ)
    (hks : ∀ m < (𝐊𝐒 i tR tL j k ksJ).length, kD[vbD + m]? = (𝐊𝐒 i tR tL j k ksJ)[m]?)
    (hone : ∀ (v : Fin N) (i' j' : ℕ), kD[v.val]? = some (.rot i' j' none) → cz v = code 1) :
    RotTopLabels code (CExpr.varKinds (𝐅 Δ)) (List.ofFn cz) vbD
      ((𝐊𝐒 i tR tL j k ksJ).length - ksJ.length) := by
  refine rotTopLabels_of_codes fun m hm hk => ?_
  obtain ⟨i', j', hkey⟩ := rotPrefix_occ_key Cat K r cands hi hJ hΔ hm hk
  have hD : kD[vbD + m]? = some (.rot i' j' none) := by rw [hks m (by omega), hkey]
  have hlt : vbD + m < N := lt_of_lt_of_le (List.getElem?_eq_some_iff.mp hD).1 hN
  have h1 := hone ⟨vbD + m, hlt⟩ i' j' hD
  rw [List.getElem?_eq_getElem (by simpa using hlt), List.getElem_ofFn]
  exact congrArg some h1

end Node

/-! ## The prefix of the disc before the final pairing -/

section Mid

variable {L : PlanarCounting.Statement.ExactFieldPresentation} {RT : RecordDatum L} {n d : ℕ}
  {code : RT.Perms ↪ Fin d}

/-- The unit labels of a prefix of the variables, on fewer variables. -/
theorem RotTopLabels.prefix {ks ks' : List (Option (Fin n))} {y : List (Fin d)} {v m m' : ℕ}
    (h : RotTopLabels code ks y v m) (hks : ∃ t, ks = ks' ++ t) (hm : m' ≤ m) : RotTopLabels code ks' y v m' := by
  obtain ⟨t, rfl⟩ := hks
  intro j hj hk
  exact h j (by omega) (by rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp hk).1]; exact hk)

variable {P : PlusData} (Cat : PlusCatalogue P) (K : RecordKit) (r : Record)

set_option quotPrecheck false
set_option hygiene false

local notation "𝐊𝐒" => rotDiscKeysS Cat r.program (Record.discLeg Cat K r) K (r.exprLegs K) seamCtrA seamCtrI
local notation "𝐅" Δ:arg => flatten Cat r.program (Disc.term (plusKinds Cat r.program) Δ)

/-- **The unit labels of the inserted prefix, before the final pairing**: from the unit labels of the occurrences of
the disc with the seams before the variables of the disc of the map of the form, those of its part before the final
pairing, before the variables of the disc of the map of the form. -/
theorem rotTopLabels_mid {i tR tL j k : ℕ} {Δj : Disc Letter (Section14Composite.Piece P)} {ksJ : List PlusVarKey}
    {oR oL : Option (RotSide P)} {ss : List (Option (RotSide P) × Option (RotSide P))} {c₁ c₂ : List Item}
    (hJ : Keyed Cat K r (Record.discLeg Cat K r) (𝐅 Δj) ksJ)
    (hE : Keyed Cat K r (Record.discLeg Cat K r) (𝐅 (rotDisc' Cat r.program oR oL ss c₁ c₂ Δj))
      (𝐊𝐒 i tR tL j k ksJ))
    {y : List (Fin d)} {v : ℕ}
    (h : RotTopLabels code (CExpr.varKinds (𝐅 (rotDisc' Cat r.program oR oL ss c₁ c₂ Δj))) y v
      ((𝐊𝐒 i tR tL j k ksJ).length - ksJ.length)) :
    RotTopLabels code
      (CExpr.varKinds (𝐅 (rotMidDisc Cat r.program oR oL ss (rotPorts Cat r.program c₁) Δj))) y v
      (nVars (𝐅 (rotMidDisc Cat r.program oR oL ss (rotPorts Cat r.program c₁) Δj)) - nVars (𝐅 Δj)) := by
  have hsplit : CExpr.varKinds (𝐅 (rotDisc' Cat r.program oR oL ss c₁ c₂ Δj)) =
      CExpr.varKinds (𝐅 (rotMidDisc Cat r.program oR oL ss (rotPorts Cat r.program c₁) Δj)) ++
        CExpr.varKinds (CExpr.tensor (Cat.idPorts r.program [])
          (.tensor (Cat.capPorts r.program (Section14Composite.leafPorts Cat r.program
            (Cat.pws r.program (Cat.ports r.program c₁))))
            (Cat.idPorts r.program (Section14Composite.leafPorts Cat r.program
              (Cat.pws r.program (Cat.ports r.program c₂) ++ Cat.pws r.program (Cat.ports r.program c₁)))))) := by
    rw [rotDisc'_flatten_pair]; rfl
  have hlE : nVars (𝐅 (rotDisc' Cat r.program oR oL ss c₁ c₂ Δj)) = (𝐊𝐒 i tR tL j k ksJ).length := by
    rw [nVars, varKinds_eq_map_plusVarLeaves, List.length_map, hE.1]
  have hlJ : nVars (𝐅 Δj) = ksJ.length := by
    rw [nVars, varKinds_eq_map_plusVarLeaves, List.length_map, hJ.1]
  have hle : nVars (𝐅 (rotMidDisc Cat r.program oR oL ss (rotPorts Cat r.program c₁) Δj)) ≤
      nVars (𝐅 (rotDisc' Cat r.program oR oL ss c₁ c₂ Δj)) := by
    simp only [nVars, hsplit, List.length_append]; omega
  exact h.prefix ⟨_, hsplit⟩ (by omega)

end Mid

/-! ## At the root -/

section Root

open SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle
  SymPlGH.Paper.MovingNames SymPlGH.Evaluation.Summation SymPlGH.Paper.Section14RecordKit
  SymPlGH.Paper.Decorations SymPlGH.Paper.WireSystemRoute
attribute [local instance] Classical.propDecidable


variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  {X : RouteEntrance D DL DR C} [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  {period' : ℕ} {Cp : FramedCyclicPresentation D period'}

set_option quotPrecheck false
set_option hygiene false

/-- The keys of the expansion of the record. -/
local notation "𝐤𝐓" => Record.textKeys (concreteCat X) (recordKit X Cp.tagPeriod)
  (rotTextKeys (concreteCat X) r.program (r.exprLegs (recordKit X Cp.tagPeriod))) r

/-- The keys of the disc of the node `root` of the family with the seams. -/
local notation "𝐤𝐃" => Record.discKeys' (concreteCat X) (recordKit X Cp.tagPeriod) cands r
  (rotDiscKeysS (concreteCat X) r.program (Record.discLeg (concreteCat X) (recordKit X Cp.tagPeriod) r)
    (recordKit X Cp.tagPeriod) (r.exprLegs (recordKit X Cp.tagPeriod)) seamCtrA seamCtrI) root

/-- The lifted letters of the expansion on the letters of its untyped datum. -/
local notation "𝐓𝐋𝐔" => routeLiftedU (plusTD X (routeTyping X) (concExtra X)) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X) (plusCore X (routeTyping X) (concExtra X))

/-- The code legs of the typed datum of the expansion on its slots. -/
local notation "𝐂𝐋" => RecordCodeLegs.ofSlots (plusTDatum X (routeTyping X) (concExtra X)) (le_refl _)
  (plusTD_laws X (routeTyping X) (concExtra X))

/-- **No variable of the expansion has the key of a local tensor of a map of a rotated form.** -/

local notation "𝐊𝐒" => rotDiscKeysS (concreteCat X) r.program (Record.discLeg (concreteCat X) (recordKit X Cp.tagPeriod) r)
  (recordKit X Cp.tagPeriod) (r.exprLegs (recordKit X Cp.tagPeriod)) seamCtrA seamCtrI
local notation "𝐅" Δ:arg => flatten (concreteCat X) r.program (Disc.term (plusKinds (concreteCat X) r.program) Δ)

set_option maxHeartbeats 2000000 in
/-- **The occurrences of the inserted prefix read the unit label at the root**: at the tuple of the disc read off a
tuple `z` of the expansion through the bridge, with the labels `cz'` it names, at a map of a rotated form whose disc
with the seams carries its keys from the variable `vbD` of the disc of the root on, the occurrences before the
variables of the disc of the map of the form read the unit label. -/
theorem rotTopLabels_root (cands : Bool → List Letter) {r : Record} (root : ℕ) (t : PlusClosedText X Cp r)
    (tD : PlusDiscText X Cp r) (hroot : tD.IsRoot' cands root)
    (fill : plusTextTupleOf t.hE → plusTextTupleOf tD.hE) (ok : plusTextTupleOf t.hE → Prop)
    (hfill : ∀ (z : plusTextTupleOf t.hE) (v : Fin tD.ps.length) (i j : ℕ),
      𝐤𝐃[v.val]? = some (.rot i j none) →
        (𝐂𝐋).kindBlocks (textLabelCode (plusTDatum X (routeTyping X) (concExtra X)))
            ((𝐓𝐋𝐔).liftKindAt 1 tD.E (CExpr.selectOf (plusX X (routeTyping X) (concExtra X)) (runWs X Cp r) tD.hE v)).kindIndex
            (textLabelCode (plusTDatum X (routeTyping X) (concExtra X)) 1) =
          some (SymPlGH.Evaluation.Summation.blocksOf (plusVarWidth tD.hE) (fill z) v))
    (z : plusTextTupleOf t.hE)
    (cz' : Fin tD.ps.length → Fin (textLabelCount (plusTDatum X (routeTyping X) (concExtra X))))
    (hn : PlusNames (runWs X Cp r) tD.hE ((keyBridgeL t.hE tD.hE 𝐤𝐓 𝐤𝐃 fill ok).tuple z) cz')
    {i tR tL j k : ℕ} {Δj Δ : Disc Letter (Section14Composite.Piece (plusDataKit X (routeBlocks X) (routeBanks X)))} {ksJ : List PlusVarKey}
    (hi : r.exprs.getD i (.cup 0) = .rotMap tR tL j k)
    (hJ : Keyed (concreteCat X) (recordKit X Cp.tagPeriod) r
      (Record.discLeg (concreteCat X) (recordKit X Cp.tagPeriod) r) (𝐅 Δj) ksJ)
    (hΔ : rotMapDisc' (concreteCat X) r.program (Record.discLeg (concreteCat X) (recordKit X Cp.tagPeriod) r) cands
      (recordKit X Cp.tagPeriod) (r.exprLegs (recordKit X Cp.tagPeriod)) (some Δj) i tR tL j k = some Δ)
    (vbD : ℕ) (hks : ∀ m < (𝐊𝐒 i tR tL j k ksJ).length, 𝐤𝐃[vbD + m]? = (𝐊𝐒 i tR tL j k ksJ)[m]?) :
    RotTopLabels (textLabelCode (plusTDatum X (routeTyping X) (concExtra X))) (CExpr.varKinds (𝐅 Δ))
      (List.ofFn cz') vbD ((𝐊𝐒 i tR tL j k ksJ).length - ksJ.length) := by
  have hF := discRotNone_root' (Cat := concreteCat X) (K := recordKit X Cp.tagPeriod) (r := r) cands root tD.Δ hroot
  have hlen : tD.ps.length = (plusVarLeaves (flatten (concreteCat X) r.program
      (tD.Δ.term (plusKinds (concreteCat X) r.program)))).length := by
    rw [plusVarCount_expandVars _ _ _ tD.hE]
    exact plusVarCount_eq_length _
  have hN : 𝐤𝐃.length ≤ tD.ps.length := by rw [hF.length_eq, hlen]
  exact rotTopLabels_nodeKeys (concreteCat X) (recordKit X Cp.tagPeriod) r cands hi hJ hΔ 𝐤𝐃 cz' hN vbD hks
    (fun v i' j' hv => rotOne_tuple cands root t tD fill ok hfill z v i' j' hv cz' hn)

end Root

end SymPlGH.Paper.Section14Record
