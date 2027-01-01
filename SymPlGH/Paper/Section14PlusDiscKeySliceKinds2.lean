module

public import SymPlGH.Paper.Section14PlusDiscKeySliceKinds
public import SymPlGH.Paper.Section14PlusDiscNodeChildPair
public import SymPlGH.Paper.Section14PlusDiscNodeChildRot

/-!
# The keys of the disc of the root at the child of a node with the keys of its child (Section 14.10, Lemma 14.36)

When the disc of a node has the keys of the disc of its child (a closing, a rotation, a composite of maps kept as the
disc of its first node), its variables are those of the disc of the child: the disc of the child stands inside it, with
as many variables. So at the place of the child the first variable is the first variable of the place of the node
(`Record.dKeySliceL_squeeze`), and the keys there are those of the child.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.Evaluation.Odd.Record SymPlGH.NativeOwner
open SymPlGH.Paper.Section14Composite SymPlGH.Paper.Decorations

section Bounds

variable {n : ℕ} {S : CouponSignature n}

/-- **A part at a path inside a part** stands at the leaf `compressedBase`, its variables among those of the outer
part. -/
theorem posAt_sub_bounds {c : CExpr S} :
    ∀ (q : List Step) (d e : CExpr S) (o i v : ℕ), PosAt c d o i v → compressedSub d q = some e →
      ∃ i' v', PosAt c e (compressedBase d q o) i' v' ∧ v ≤ v' ∧ v' + nVars e ≤ v + nVars d
  | [], d, e, o, i, v, h, hq => by
      simp only [compressedSub, Option.some.injEq] at hq; subst hq
      exact ⟨i, v, by simpa [compressedBase] using h, le_rfl, le_rfl⟩
  | s :: q, d, e, o, i, v, h, hq => by
      cases s <;> cases d <;> simp only [compressedSub, reduceCtorEq] at hq
      · obtain ⟨i', v', h', h1, h2⟩ := posAt_sub_bounds q _ e _ _ _ h.compL hq
        refine ⟨i', v', h', h1, ?_⟩
        simp only [nVars, CExpr.varKinds, List.length_append] at h2 ⊢; omega
      · obtain ⟨i', v', h', h1, h2⟩ := posAt_sub_bounds q _ e _ _ _ h.compR hq
        refine ⟨i', v', h', by omega, ?_⟩
        simp only [nVars, CExpr.varKinds, List.length_append] at h2 ⊢; omega
      · obtain ⟨i', v', h', h1, h2⟩ := posAt_sub_bounds q _ e _ _ _ h.tens_l hq
        refine ⟨i', v', h', h1, ?_⟩
        simp only [nVars, CExpr.varKinds, List.length_append] at h2 ⊢; omega
      · obtain ⟨i', v', h', h1, h2⟩ := posAt_sub_bounds q _ e _ _ _ h.tens_r hq
        refine ⟨i', v', h', by omega, ?_⟩
        simp only [nVars, CExpr.varKinds, List.length_append] at h2 ⊢; omega

end Bounds

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit} {cands : Bool → List Letter} {r : Record}
  {rotD : ℕ → ℕ → ℕ → ℕ → ℕ → List PlusVarKey → List PlusVarKey}
  {Δr : Disc Letter (Section14Composite.Piece P)} {ext : ExtLetterEs}

set_option quotPrecheck false
set_option hygiene false

local notation "𝐊" => plusKinds Cat r.program
local notation "𝐜𝐃" => flatten Cat r.program (Δr.term (𝐊))
local notation "𝐅" δ:arg => flatten Cat r.program (Disc.term 𝐊 δ)
local notation "𝐤𝐩" => Record.keyPartsAt Cat K cands r rotD
local notation "𝐋" => Record.DLinkDisc Cat K r (Record.discLeg Cat K r) cands ext Δr
local notation "𝐒𝐝" => Record.DKeySlice Cat K cands r rotD Δr

/-- **A part inside a part with as many variables**: the keys at the outer place are the keys at the inner one. -/
theorem Record.dKeySliceL_squeeze {ks : List PlusVarKey} {Pth q : List Step} {d e : CExpr P.R.signature}
    (hd : compressedSub (𝐜𝐃) Pth = some d) (he : compressedSub (𝐜𝐃) (Pth ++ q) = some e)
    (hn : nVars e = nVars d) (hs : Record.DKeySliceL Cat K cands r rotD Δr ks Pth) :
    Record.DKeySliceL Cat K cands r rotD Δr ks (Pth ++ q) := by
  obtain ⟨i0, v0, h0⟩ := posAt_of_compressedSub hd
  have hq : compressedSub d q = some e := by rw [compressedSub_append_bind, hd] at he; exact he
  obtain ⟨i', v', h', h1, h2⟩ := posAt_sub_bounds q d e _ _ _ h0 hq
  have hv : v' = v0 := by omega
  subst hv
  refine Record.dKeySliceL_of_ref (e0 := e) (i0 := i') (v0 := v') ?_ fun m hm => hs _ _ _ h0 m hm
  rw [compressedBase_append_of _ _ _ _ _ hd]
  exact h'

/-- **The child of a node with the keys of the child, at a place inside the place of the node.** -/
theorem Record.dKeySlice_squeeze (hrot : RotDiscLeavesOK' Cat K cands r rotD) {i o a oa : ℕ} {Pth q : List Step}
    {F Fa : Disc Letter (Section14Composite.Piece P)} {σ τa : ℕ → ℕ} {E' Ea : List LetterEntry}
    (hlink : 𝐋 i o Pth F σ E') (hla : 𝐋 a oa (Pth ++ q) Fa τa Ea) (hK : (𝐤𝐩 i).disc = (𝐤𝐩 a).disc)
    (hs : 𝐒𝐝 i Pth) : 𝐒𝐝 a (Pth ++ q) := by
  have hn : nVars (𝐅 Fa) = nVars (𝐅 F) := by
    rw [Record.plusVarCount_dLink hrot hla, Record.plusVarCount_dLink hrot hlink, hK]
  obtain ⟨-, -, hF, -, -⟩ := hlink
  obtain ⟨-, -, hFa, -, -⟩ := hla
  exact Record.dKeySliceL_squeeze (compressedSub_flatten (Cat := Cat) (ws := r.program) (FamDiscAt.sub hF))
    (compressedSub_flatten (Cat := Cat) (ws := r.program) (FamDiscAt.sub hFa)) hn (hK ▸ hs)

/-! ## A closing and a rotation -/

/-- **The keys at the child of a closing**, where the disc of the node is valid and the entries of the child stand in
those of the node under the first arm of the pairing. -/
theorem Record.dKeySlice_child_close (hrot : RotDiscLeavesOK' Cat K cands r rotD) {i o a n p : ℕ}
    (he : r.exprs[i]? = some (.close a n p)) {Pth : List Step} {F : Disc Letter (Section14Composite.Piece P)}
    {σ : ℕ → ℕ} {E' : List LetterEntry} (hlink : 𝐋 i o Pth F σ E') (hs : 𝐒𝐝 i Pth)
    (hv : ∀ Δ, (Record.partsAt' Cat (Record.discLeg Cat K r) cands K r i).disc = some Δ → Δ.Valid (𝐊))
    (hL : ∀ e ∈ (Record.letterEs' Cat K r (Record.discLeg Cat K r) cands ext a
        (Record.childOff Cat K r i [Step.compL] o)).1,
      ([Step.compL] ++ e.1, e.2) ∈ (Record.letterEs' Cat K r (Record.discLeg Cat K r) cands ext i o).1) :
    ∃ q Fa τa Ea, 𝐋 a (Record.childOff Cat K r i [Step.compL] o) (Pth ++ q) Fa τa Ea ∧ 𝐒𝐝 a (Pth ++ q) := by
  obtain ⟨da, L, Y, R, pp, G, Wp, s, τ, D, L', R', τd, Ea, -, hΔ, -, -, -, -, -, -, -, -, -, -, hla⟩ :=
    Record.dLink_child_close_exact he hlink hv hL
  simp only [List.append_assoc] at hla
  refine ⟨_, _, _, _, hla, Record.dKeySlice_squeeze hrot hlink hla ?_ hs⟩
  change (Record.partsEnv' Cat K cands r i).disc = _ at hΔ
  have ha : a < i := by
    by_contra h
    rw [Record.partsEnv'_node he (by intro _ _ _ _ h; cases h)] at hΔ
    simp only [nodeParts, Record.envParts'_eq_none h] at hΔ
    simp_all
  rw [Record.keyPartsAt_eq he]
  simp [nodeDiscKeys, KeyParts.ofDisc, ha]

/-- **The keys at the child of a rotation**, where the disc of the node is valid and the entries of the child stand in
those of the node inside the wraps. -/
theorem Record.dKeySlice_child_rotate (hrot : RotDiscLeavesOK' Cat K cands r rotD) {i o a k : ℕ}
    (he : r.exprs[i]? = some (.rotate a k)) {Pth : List Step} {F : Disc Letter (Section14Composite.Piece P)}
    {σ : ℕ → ℕ} {E' : List LetterEntry} (hlink : 𝐋 i o Pth F σ E') (hs : 𝐒𝐝 i Pth)
    (hv : ∀ Δ, (Record.partsAt' Cat (Record.discLeg Cat K r) cands K r i).disc = some Δ → Δ.Valid (𝐊))
    (hL : ∀ c, (r.exprLegs K a).bind (fun la => splitItems r.program k la.2) = some c →
      ∀ e ∈ (Record.letterEs' Cat K r (Record.discLeg Cat K r) cands ext a
        (Record.childOff Cat K r i [Step.compR, Step.compL, Step.tens_r, Step.tens_l] o)).1,
        (rotatePath c.1.length ++ e.1, e.2) ∈ (Record.letterEs' Cat K r (Record.discLeg Cat K r) cands ext i o).1) :
    ∃ q Fa τa Ea, 𝐋 a (Record.childOff Cat K r i [Step.compR, Step.compL, Step.tens_r, Step.tens_l] o) (Pth ++ q)
      Fa τa Ea ∧ 𝐒𝐝 a (Pth ++ q) := by
  obtain ⟨c, da, Yd, R, pp, G, Wp, s, τ, D, R', p, Fa, τa, Ea, -, -, hΔ, -, -, -, -, -, -, -, -, hla⟩ :=
    Record.dLink_child_rotate_exact he hlink hv hL
  simp only [List.append_assoc] at hla
  refine ⟨_, _, _, _, hla, Record.dKeySlice_squeeze hrot hlink hla ?_ hs⟩
  change (Record.partsEnv' Cat K cands r i).disc = _ at hΔ
  have ha : a < i := by
    by_contra h
    rw [Record.partsEnv'_node he (by intro _ _ _ _ h; cases h)] at hΔ
    simp only [nodeParts, Record.envParts'_eq_none h] at hΔ
    simp_all
  rw [Record.keyPartsAt_eq he]
  simp [nodeDiscKeys, KeyParts.ofDisc, ha]

/-! ## A composite of maps -/

local notation "𝐒𝐛" => Record.DKeySliceBody Cat K cands r rotD Δr
local notation "𝐒𝐩" => Record.DKeySlicePort Cat K cands r rotD Δr

set_option maxHeartbeats 1600000 in
/-- **The keys at the children of a composite of maps**: where the disc of the first node is kept, the child at the
place of the node; otherwise as for `compParts`, at the local tensor in its port of the first node and the discs and legs
of the construction (C1) of the second. -/
theorem Record.dKeySlice_child_mcomp (hrot : RotDiscLeavesOK' Cat K cands r rotD) {i o a b : ℕ}
    (he : r.exprs[i]? = some (.mcomp a b)) {Pth : List Step} {F : Disc Letter (Section14Composite.Piece P)}
    {σ : ℕ → ℕ} {E' : List LetterEntry} (hlink : 𝐋 i o Pth F σ E') (hs : 𝐒𝐝 i Pth) :
    ((∃ (Δa : Disc Letter (Section14Composite.Piece P)) (t : Term Letter (Section14Composite.Piece P))
        (T : List Item), (Record.partsAt' Cat (Record.discLeg Cat K r) cands K r a).disc = some Δa ∧
        (Record.partsAt' Cat (Record.discLeg Cat K r) cands K r b).port = some t ∧
        (r.exprLegs K b).map Prod.snd = some T ∧ t.atoms = 0 ∧ GapsOK Cat r.program Δa T) ∧
      ∃ Ea, 𝐋 a (Record.childOff Cat K r i [Step.compL] o) Pth F σ Ea ∧ 𝐒𝐝 a Pth) ∨
    (∃ (l : Term Letter (Section14Composite.Piece P)) (Wp : List Step) (B : Body Letter (Section14Composite.Piece P))
      (σG : ℕ → ℕ) (Eb : List LetterEntry),
      Record.DLinkPort Cat K r (Record.discLeg Cat K r) cands ext Δr a (Record.childOff Cat K r i [Step.compL] o)
        (Pth ++ Wp ++ [Step.compL]) l ∧ 𝐒𝐩 a (Pth ++ Wp ++ [Step.compL]) ∧
      Record.DLinkBody Cat K r (Record.discLeg Cat K r) cands ext Δr b (Record.childOff Cat K r i [Step.compR] o)
        (Pth ++ Wp ++ [Step.compR]) B .nil σG Eb ∧ 𝐒𝐛 b (Pth ++ Wp ++ [Step.compR])) := by
  obtain ⟨hi, he'⟩ := List.getElem?_eq_some_iff.mp he
  have hlink0 := hlink
  obtain ⟨Δi, hΔi, hF, hh, hroot⟩ := hlink
  have hΔ' : (Record.partsEnv' Cat K cands r i).disc = some Δi := hΔi
  rw [Record.partsEnv'_node he (by intro _ _ _ _ h; cases h)] at hΔ'
  simp only [nodeParts] at hΔ'
  by_cases hc : ∃ Δa t T, (Record.envParts' Cat (Record.discLeg Cat K r) cands K r i a).disc = some Δa ∧
      (Record.envParts' Cat (Record.discLeg Cat K r) cands K r i b).port = some t ∧
      (r.exprLegs K b).map Prod.snd = some T ∧ t.atoms = 0 ∧ GapsOK Cat r.program Δa T
  · left
    obtain ⟨Δa, t, T, hA, hB, hT, hct⟩ := hc
    obtain ⟨ha, hda⟩ := envParts'_disc Cat _ cands K r hA
    have hb : b < i := by by_contra h; simp [Record.envParts', h] at hB
    simp only [regroupParts, hA, hB, hT, ite_eq_left hct, discParts, Option.some.injEq] at hΔ'
    subst hΔ'
    have hK : (𝐤𝐩 i).disc = (𝐤𝐩 a).disc := by
      rw [Record.keyPartsAt_eq he]
      simp only [nodeDiscKeys]
      rw [← Record.envParts'_of_lt ha, ← Record.envParts'_of_lt hb, hA, hB, hT]
      simp [hct, KeyParts.ofDisc, ha]
    obtain ⟨E0, h2, hs'⟩ := DiscInsE.sub (E0 := (Record.letterEs' Cat K r (Record.discLeg Cat K r) cands ext a
        (Record.childOff Cat K r i [Step.compL] o)).1) (fun e he => by
      rw [Record.letterEs', dite_eq_left_of_eq_true (eq_true hi)]
      simp only [he', ha, hb, dite_true, hA, hB, hT, hct, and_self, ite_true, List.mem_cons]
      exact Or.inr he) hh
    refine ⟨⟨Δa, t, T, hda, by simpa [Record.envParts', hb] using hB, hT, hct⟩, E0,
      ⟨Δa, hda, hF, h2, fun e he => hroot e (hs' e he)⟩, Record.dKeySliceL_congr (by rw [hK]) hs⟩
  · right
    have hcomp : (compParts Cat r.program (Record.envParts' Cat (Record.discLeg Cat K r) cands K r i a)
        (Record.envParts' Cat (Record.discLeg Cat K r) cands K r i b)).disc = some Δi := by
      revert hΔ'
      unfold regroupParts
      split
      · rename_i Δa t T hA hB hT
        rw [ite_eq_right (fun h => hc ⟨Δa, t, T, hA, hB, hT, h⟩)]
        exact id
      · exact id
    unfold compParts at hcomp
    rcases hl : (Record.envParts' Cat (Record.discLeg Cat K r) cands K r i a).port with _ | l <;>
      rcases hb0 : (Record.envParts' Cat (Record.discLeg Cat K r) cands K r i b).body with _ | bb <;>
      simp only [hl, hb0, reduceCtorEq] at hcomp
    split_ifs at hcomp with hat
    · simp only [discParts, Option.some.injEq] at hcomp
      have ha : a < i := by by_contra h; simp [Record.envParts', h] at hl
      have hb : b < i := by by_contra h; simp [Record.envParts', h] at hb0
      have hl' : (Record.partsAt' Cat (Record.discLeg Cat K r) cands K r a).port = some l := by
        simpa [Record.envParts', ha] using hl
      have hbb : (Record.partsAt' Cat (Record.discLeg Cat K r) cands K r b).body = some bb := by
        simpa [Record.envParts', hb] using hb0
      subst hcomp
      have hL : (Record.letterEs' Cat K r (Record.discLeg Cat K r) cands ext i o).1 =
          innerL [Step.compL] (Record.letterEs' Cat K r (Record.discLeg Cat K r) cands ext a
            (Record.childOff Cat K r i [Step.compL] o)).2.2 ++
          prefL [Step.compR] (Record.letterEs' Cat K r (Record.discLeg Cat K r) cands ext b
            (Record.childOff Cat K r i [Step.compR] o)).2.1 := by
        rw [Record.letterEs', dite_eq_left_of_eq_true (eq_true hi)]
        simp only [he', ha, hb, dite_true]
        split
        · rename_i Δa t T hA hB hT
          rw [ite_eq_right (fun hc' => hc ⟨Δa, t, T, hA, hB, hT, hc'⟩)]
        · rfl
      obtain ⟨G, Wp, s, σG, B, Eb, hw, hG, -, -, -, hport, hbody⟩ :=
        Record.dLink_comp_exact hl' hbb hΔi hL hlink0
      have hK : (𝐤𝐩 i).disc = (𝐤𝐩 a).port ++ (𝐤𝐩 b).body := by
        rw [Record.keyPartsAt_eq he]
        simp only [nodeDiscKeys]
        rw [← Record.envParts'_of_lt ha, ← Record.envParts'_of_lt hb]
        split
        · rename_i Δa t T hA hB hT
          rw [ite_eq_right (fun h => hc ⟨Δa, t, T, hA, hB, hT, h⟩)]
          simp [KeyParts.comp, KeyParts.ofDisc, ha, hb]
        · simp [KeyParts.comp, KeyParts.ofDisc, ha, hb]
      have h := Record.dKeySlice_comp_of hrot hK hl' hF hs hw hG
      exact ⟨l, Wp, B, σG, Eb, hport, h.1, hbody, h.2⟩

end SymPlGH.Paper.Section14Record
