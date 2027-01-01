module

public import SymPlGH.Paper.Section14PlusDiscEntKinds
public import SymPlGH.Paper.Section14PlusDiscEntIdAppend
public import SymPlGH.Paper.Section14PlusDiscFamilySurfEntry
public import SymPlGH.Paper.Section14PlusDiscFamilySurfRun
public import SymPlGH.Paper.Section14PlusDiscFamilyGroupTreeAt
public import SymPlGH.Paper.Section14PlusDiscNodeInvChild

/-!
# The typed letters of the images at a composite of maps (Section 14.10, Lemma 14.47)

A composite of maps `a ; b` whose second node is a tree of identities, the cups placeable at every gap, is kept as the
disc of its first node: the letters of the identities of `b` are read at the target of that disc (`LetterPart.front`),
moved by the cups placed later (`DiscInsE.front`, `SurfAt.letterAtEntry`). The typed letter of a leaf of a tree of
identities is the typed letter of its target at its place (`isIdTree_entry`), the target of the expansion is the front
of the disc in the typed letters, and a cup keeps the lifted letters of the old front at their moved places
(`DiscInsAt.typed_slot`); so the typed letters of the identities are at their images (`Record.entSim_mcompKeep`).
Otherwise the composite is a construction (C1), as an application. Together: `Record.entInv_mcomp_full_at`, which needs
no hypothesis on the identities.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.Evaluation.Odd.Record SymPlGH.NativeOwner
open SymPlGH.Evaluation.Odd.Record.EvenProg (inPC outPC)
open SymPlGH.Paper.Section14Composite SymPlGH.Paper.Decorations

section Tree

variable {P : PlusData} {RT : RecordDatum P.L} {H : Type} [Group H] {T : LiftedLetters RT P.R.letters H}
  {ws : WordProgram}

set_option quotPrecheck false
set_option hygiene false
local notation "𝐎" => outPC T P.X ws
local notation "𝐋" => outLettersC P.X ws
local notation "𝐄" => LeafEntry T (inPC T P.X ws) 𝐎 P.X ws

/-- **Every typed letter of a leaf of a tree of identities is read at the target of the tree.** -/
theorem isIdTree_entry : ∀ {c : CExpr P.R.signature}, IsIdTree c → ∀ (l : H) (o : ℕ) (x : ℕ × ℕ) (a : Fin RT.letters),
    𝐄 l c o x a → ∃ j : ℕ, ((runTgt ws c o)[j]?).map Prod.fst = some x ∧ (T.word (𝐋 c) (permLift (𝐎 c) l))[j]? = some a
  | _, .identity p, l, o, x, a, ⟨e, he, j, hj⟩ => by
      simp only [leafInfo, List.mem_singleton] at he
      subst e
      exact ⟨j, hj.elim (fun h => h) (fun h => h)⟩
  | _, @IsIdTree.tensor _ _ f g hf hg, l, o, x, a, ⟨e, he, k, hk⟩ => by
      rw [leafInfo, List.mem_append] at he
      have hrl := length_runTgt_outL (X := P.X) (ws := ws) f o
      simp only [runTgt, outPC, outLettersC, wordPerm_append, T.word_append]
      rcases he with he | he
      · obtain ⟨j, hx, ha⟩ := isIdTree_entry hf _ _ x a ⟨e, he, k, hk⟩
        have hj := (List.getElem?_eq_some_iff.mp ha).1
        rw [LiftedLetters.length_word] at hj
        refine ⟨j, ?_, ?_⟩
        · rw [List.getElem?_append_left (by omega)]
          exact hx
        · rw [List.getElem?_append_left (by rw [LiftedLetters.length_word]; exact hj)]
          simpa only [outPC, permLift, mul_inv_rev, mul_assoc] using ha
      · obtain ⟨j, hx, ha⟩ := isIdTree_entry hg _ _ x a ⟨e, he, k, hk⟩
        refine ⟨(𝐋 f).length + j, ?_, ?_⟩
        · rw [List.getElem?_append_right (by omega), hrl, Nat.add_sub_cancel_left]
          exact hx
        · rw [List.getElem?_append_right (by rw [LiftedLetters.length_word]; omega),
            LiftedLetters.length_word, Nat.add_sub_cancel_left]
          simpa only [outPC, permLift, mul_inv_rev, mul_assoc, mul_inv_cancel_left] using ha

end Tree

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit} {r : Record}
  {leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature} {cands : Bool → List Letter}
  {ext : ExtLetterEs} {extMap : ℕ → ℕ → ℕ → List ℕ → ℕ × ℕ → Option (ℕ × ℕ)}
  {RT : RecordDatum P.L} {H : Type} [Group H] {T : LiftedLetters RT P.R.letters H} {d : ℕ}
  {act : H → RT.Perms → RT.Perms} {U : ℕ × ℕ → Prop} {Δr : Disc Letter (Section14Composite.Piece P)}
  {extCov : ℕ → ℕ → List ℕ → ℕ × ℕ → Prop} {dimE : ℕ → ℕ} {wk : ℕ → Word} {m₀ : ℕ}

set_option quotPrecheck false
set_option hygiene false

local notation "𝐖" => Cat.plusProgram r.program
local notation "𝐊" => plusKinds Cat r.program
local notation "𝐜𝐃" => flatten Cat r.program (Δr.term (𝐊))
local notation "𝐅" => fun (t : Disc Letter (Section14Composite.Piece P)) => flatten Cat r.program (t.term 𝐊)
local notation "𝐄" => (Record.letterEs' Cat K r leg cands ext r.rootNode 0).1
local notation "𝐌" => Record.letterMapD' Cat K r leg cands ext extMap 𝐜𝐃
local notation "𝐈" => inPC T P.X (𝐖)
local notation "𝐎" => outPC T P.X (𝐖)
local notation "𝐄𝐒" => Record.EntSim Cat K r leg cands ext extMap T 𝐈 𝐎 P.X U Δr
local notation "𝐄𝐈" => Record.EntInv Cat K r leg cands ext extMap T 𝐈 𝐎 P.X U Δr

/-- **The identities of a composite of maps kept as the disc of its first node**, at a place of the node whose right
lift is that of its expansion: the front entry of the identities of `b` after the cups placed later is a root entry. -/
theorem Record.entSim_mcompKeep (hσ : ∀ a : Letter, T.σ (P.X.letterOf (dualLetter a)) = (T.σ (P.X.letterOf a))⁻¹)
    (hvR : Δr.Valid 𝐊) (hdR : PartsDen Cat r.program (Δr.term 𝐊)) (hpiece : PieceHyps Cat r.program dimE)
    (hext : ∀ base o tag args x y, extMap base o tag args x = some y → extCov o tag args x)
    (hap : 𝐄.Pairwise (CoverApart extCov))
    {i o a b : ℕ} {Δa : Disc Letter (Section14Composite.Piece P)} (hg : IsIdTree (Record.xAt Cat K r b))
    (hΔ : (Record.partsAt' Cat leg cands K r i).disc = some Δa)
    (hxi : Record.xAt Cat K r i = .comp (Record.xAt Cat K r a) (Record.xAt Cat K r b))
    (hout : outLettersC P.X (𝐖) (Record.xAt Cat K r i) = (Δa.front 𝐊).map P.X.letterOf)
    (hE : ([], [], [], o + leafCount (Record.xAt Cat K r a),
      LetterPart.front (idTreeLens (𝐖) (Record.xAt Cat K r b)) 0 0 none) ∈ (Record.letterEs' Cat K r leg cands ext i o).1)
    {Pth : List Step} {F : Disc Letter (Section14Composite.Piece P)} {σ : ℕ → ℕ} {E' : List LetterEntry}
    (hlink : Record.DLinkDisc Cat K r leg cands ext Δr i o Pth F σ E') {lT : H} {iD vbD : ℕ}
    (hD : PosAtL 𝐎 1 (𝐜𝐃) (𝐅 F) (compressedBase (𝐜𝐃) Pth 0) iD vbD lT) :
    𝐄𝐒 (Record.xAt Cat K r b) (o + leafCount (Record.xAt Cat K r a)) lT := by
  obtain ⟨Δ, hΔ', hfam, hh, hroot⟩ := hlink
  rw [hΔ] at hΔ'
  cases hΔ'
  have hvF : F.Valid 𝐊 := FamDiscAt.valid hfam hvR
  have hdF : PartsDen Cat r.program (F.term 𝐊) := FamDiscAt.partsDen hfam hdR
  have hi := hh.toAt
  intro x a' hx ha
  obtain ⟨k, hxk, hak⟩ := isIdTree_entry hg _ _ x a' ha
  obtain ⟨z, hz, rfl⟩ := Option.map_eq_some_iff.mp hxk
  obtain ⟨ho, hid⟩ := hg.identsLetter_tgt hz
  have hkl : k < (Δa.front 𝐊).length := by
    have h1 := (List.getElem?_eq_some_iff.mp hak).1
    rw [LiftedLetters.length_word] at h1
    have : (outLettersC P.X (𝐖) (Record.xAt Cat K r b)).length = (Δa.front 𝐊).length := by
      have h2 := congrArg List.length hout
      rw [hxi] at h2
      simpa [outLettersC] using h2
    omega
  obtain ⟨p', q', off', lo', hi'', hm, hw', hs⟩ := DiscInsE.front hh hE (by simp [winOK]) (by simpa using hkl)
  obtain ⟨e0, he0, hp0, -, hk0⟩ := hroot _ hm
  have hlet := SurfAt.letterAtEntry hs hfam hvR hdR hp0 hk0 ho (by simpa using hid) hw' extMap
  have hσk : σ k < (runTgt (𝐖) (𝐅 F) (compressedBase (𝐜𝐃) Pth 0)).length := by
    rw [hdF.front_length hvF]
    exact (hi.slot hkl).1
  obtain ⟨y, hy⟩ : ∃ y, (runTgt (𝐖) (𝐅 F) (compressedBase (𝐜𝐃) Pth 0))[σ k]? = some y :=
    ⟨_, List.getElem?_eq_getElem hσk⟩
  rw [zero_add, hy] at hlet
  have hM : 𝐌 z.1 = y.1 := letterMapD'_eq_of_apart Cat K r leg cands ext extMap hext _ hap he0 hlet
  refine ⟨a', ?_, rfl⟩
  rw [hM]
  obtain ⟨ht, -, hf⟩ := Disc.term_typed 𝐊 F hvF
  have hoF := (flatten_letters hpiece ht hdF).2
  rw [hf] at hoF
  refine posAtL_typed_target hD hoF (by rw [hy]; rfl) ?_
  have hsl := DiscInsAt.typed_slot T P.X.letterOf hσ hi lT hkl
  rw [hsl]
  have hob : outLettersC P.X (𝐖) (Record.xAt Cat K r b) = (Δa.front 𝐊).map P.X.letterOf := by
    rw [← hout, hxi]; rfl
  rw [← hob]
  simpa only [outPC, permLift, leftLift] using hak

/-- **The step of a composite of maps at the disc of the root**: kept as the disc of its first node, from the invariant
of the first node and the identities of the second read at the front (`Record.entSim_mcompKeep`); otherwise a
construction (C1), as an application. -/
theorem Record.entInv_mcomp_full_at (code : RT.Perms ↪ Fin d) {i o a b : ℕ} (he : r.exprs[i]? = some (.mcomp a b))
    (hw : WrapNodeAt Cat K r i o) (ih : ∀ a', a' < i → ∀ o', WrapNodeAt Cat K r a' o' → 𝐄𝐈 a' o')
    (hact : ∀ t, act t 1 = 1) (hone : ∀ a, act 1 a = a)
    (hσ : ∀ a : Letter, T.σ (P.X.letterOf (dualLetter a)) = (T.σ (P.X.letterOf a))⁻¹)
    (hvR : Δr.Valid 𝐊) (hdR : PartsDen Cat r.program (Δr.term 𝐊)) (HD : ValueHyps Cat dimE K wk m₀ leg r)
    (hnc : NoColourLegs Cat K r) (hrot : RotLaws Cat dimE K) (hS : SeamWiresExist Cat r.program cands)
    (hext : ∀ base o tag args x y, extMap base o tag args x = some y → extCov o tag args x)
    (hap : 𝐄.Pairwise (CoverApart extCov))
    (hconv : ∀ Pth Bimg Bpost σ E', Record.DLinkBody Cat K r leg cands ext Δr i o Pth Bimg Bpost σ E' →
      ∃ (F : Disc Letter (Section14Composite.Piece P)) (E'' : List LetterEntry), Bimg = .disc F .nil ∧
        Record.DLinkDisc Cat K r leg cands ext Δr i o (Pth ++ [Step.tens_l]) F σ E'') : 𝐄𝐈 i o := by
  classical
  obtain ⟨ha, hwa⟩ := Record.childAt Cat K r hw he WrapChild.mcompL
  obtain ⟨hb, hwb⟩ := Record.childAt Cat K r hw he WrapChild.mcompR
  obtain ⟨hi, he'⟩ := List.getElem?_eq_some_iff.mp he
  obtain ⟨c0, hc0, -⟩ := id hw
  have hxc := Record.xAt_mcomp hw he
  have hoL : Record.childOff Cat K r i [Step.compL] o = o := by
    simp [Record.childOff, hxc.2.2, compressedBase]
  have hoR : Record.childOff Cat K r i [Step.compR] o = o + leafCount (Record.xAt Cat K r a) := by
    simp [Record.childOff, hxc.2.2, compressedBase]
  by_cases hk : ∃ Δa t T, (Record.partsAt' Cat leg cands K r a).disc = some Δa ∧
      (Record.partsAt' Cat leg cands K r b).port = some t ∧ (r.exprLegs K b).map Prod.snd = some T ∧
      t.atoms = 0 ∧ GapsOK Cat r.program Δa T
  · obtain ⟨Δa, t, T, hA, hB, hT, hc⟩ := hk
    have hA' : (Record.envParts' Cat leg cands K r i a).disc = some Δa := by simp [Record.envParts', ha, hA]
    have hB' : (Record.envParts' Cat leg cands K r i b).port = some t := by simp [Record.envParts', hb, hB]
    have hP : Record.partsAt' Cat leg cands K r i = discParts Δa := by
      rw [partsAt'_eq_env Cat leg cands K r i hi, he',
        nodePartsWith_of_ne _ _ _ _ _ _ _ _ _ _ (by intro _ _ _ _ h; cases h)]
      simp [nodeParts, regroupParts, hA', hB', hT, hc]
    have hΔ : (Record.partsAt' Cat leg cands K r i).disc = some Δa := by rw [hP]; rfl
    have hE1 : (Record.letterEs' Cat K r leg cands ext i o).1 =
        partL [] (Record.childOff Cat K r i [Step.compR] o)
          (.front (idTreeLens (𝐖) (Record.xAt Cat K r b)) 0 0 none) ::
          (Record.letterEs' Cat K r leg cands ext a (Record.childOff Cat K r i [Step.compL] o)).1 := by
      rw [Record.letterEs', dite_eq_left_of_eq_true (eq_true hi)]
      simp only [he', ha, hb, dite_true, hA', hB', hT, hc, and_self, ite_true]
      congr 4
      funext e
      rcases e with ⟨_, c⟩
      cases c <;> rfl
    have hg : IsIdTree (Record.xAt Cat K r b) := partsAt'_port_isIdTree Cat leg cands K r hB hc.1
    obtain ⟨-, xo⟩ := Record.xAt_letters HD hi hc0
    obtain ⟨-, -, -, hfr, -, -⟩ := (Record.partsAt'_letters HD hnc hrot hS hi).1 Δa hΔ
    have hout : outLettersC P.X (𝐖) (Record.xAt Cat K r i) = (Δa.front 𝐊).map P.X.letterOf := by
      rw [xo, hfr]
    have hEm : ([], [], [], o + leafCount (Record.xAt Cat K r a),
        LetterPart.front (idTreeLens (𝐖) (Record.xAt Cat K r b)) 0 0 none) ∈
        (Record.letterEs' Cat K r leg cands ext i o).1 := by
      rw [hE1, hoR]; exact List.mem_cons_self
    refine Record.entInv_of_discParts hP hconv ?_
    intro iT vbT lT hT Pth F σ E' hlink iD vbD lD hD hl
    subst hl
    have hlink' := hlink
    obtain ⟨Δi, hΔi, hF, hh, hroot⟩ := hlink'
    rw [hΔ, Option.some.injEq] at hΔi
    subst hΔi
    obtain ⟨E0, h2, hs⟩ := DiscInsE.sub (E0 := (Record.letterEs' Cat K r leg cands ext a
        (Record.childOff Cat K r i [Step.compL] o)).1) (fun e he => by
      rw [hE1]; exact List.mem_cons_of_mem _ he) hh
    have hla : Record.DLinkDisc Cat K r leg cands ext Δr a (Record.childOff Cat K r i [Step.compL] o) Pth F σ E0 :=
      ⟨Δa, hA, hF, h2, fun e he => hroot e (hs e he)⟩
    have hT' := hT
    rw [hxc.2.2] at hT'
    have hA2 := (ih a ha _ hwa).1 _ _ _ (hoL ▸ hT'.compL) _ _ _ _ hla _ _ _ hD rfl
    rw [hoL] at hA2
    rw [hxc.2.2]
    exact Record.entSim_comp hA2 (Record.entSim_mcompKeep hσ hvR hdR HD.pieces hext hap hg hΔ hxc.2.2 hout hEm
      hlink hD)
  · have hnk : ¬ (∃ Δa t T, (Record.envParts' Cat leg cands K r i a).disc = some Δa ∧
        (Record.envParts' Cat leg cands K r i b).port = some t ∧ (r.exprLegs K b).map Prod.snd = some T ∧
        t.atoms = 0 ∧ GapsOK Cat r.program Δa T) := by
      rintro ⟨Δa, t, T, hA, hB, hT, hc⟩
      exact hk ⟨Δa, t, T, by simpa [Record.envParts', ha] using hA, by simpa [Record.envParts', hb] using hB, hT, hc⟩
    have hP : Record.partsAt' Cat leg cands K r i =
        compParts Cat r.program (Record.envParts' Cat leg cands K r i a) (Record.envParts' Cat leg cands K r i b) := by
      rw [partsAt'_eq_env Cat leg cands K r i hi, he',
        nodePartsWith_of_ne _ _ _ _ _ _ _ _ _ _ (by intro _ _ _ _ h; cases h)]
      simp only [nodeParts, regroupParts]
      rcases hA : (Record.envParts' Cat leg cands K r i a).disc with _ | Δa <;>
        rcases hB : (Record.envParts' Cat leg cands K r i b).port with _ | t <;>
        rcases hT : (r.exprLegs K b).map Prod.snd with _ | T
      all_goals first | rfl | skip
      dsimp only
      rw [ite_eq_right_iff.mpr (fun hc => absurd ⟨Δa, t, T, hA, hB, hT, hc⟩ hnk)]
    have hL : (Record.letterEs' Cat K r leg cands ext i o).1 =
        innerL [Step.compL] (Record.letterEs' Cat K r leg cands ext a (Record.childOff Cat K r i [Step.compL] o)).2.2 ++
          prefL [Step.compR] (Record.letterEs' Cat K r leg cands ext b (Record.childOff Cat K r i [Step.compR] o)).2.1 := by
      rw [Record.letterEs', dite_eq_left_of_eq_true (eq_true hi)]
      simp only [he', ha, hb, dite_true]
      split
      · rename_i Δa t T hA hB hT
        rw [ite_eq_right (fun hc => hnk ⟨Δa, t, T, hA, hB, hT, hc⟩)]
      · rfl
    rcases compParts_cases (Cat := Cat) (r := r) (Record.envParts' Cat leg cands K r i a)
      (Record.envParts' Cat leg cands K r i b) with h0 | ⟨l, bb, hl, hbb, hd⟩
    · exact Record.entInv_of_none (hP.trans h0)
    · refine Record.entInv_of_discParts (hP.trans hd) hconv ?_
      have hl' : (Record.partsAt' Cat leg cands K r a).port = some l := by simpa [Record.envParts', ha] using hl
      have hbb' : (Record.partsAt' Cat leg cands K r b).body = some bb := by simpa [Record.envParts', hb] using hbb
      have hΔ : (Record.partsAt' Cat leg cands K r i).disc = some (.local (l.src 𝐊) (some l) bb) := by
        rw [hP, hd]; rfl
      intro iT vbT lT hT Pth F σ E' hlink iD vbD lD hD hl0
      subst hl0
      obtain ⟨G, Wp, s, σG, B, Eb, hwr, hG, -, -, -, hpa, hbm⟩ := Record.dLink_comp_exact hl' hbb' hΔ hL hlink
      obtain ⟨Δ, -, hfam, -, -⟩ := hlink
      exact Record.entSim_comp_link code hact hone hσ hdR hxc.2.2 hT hfam hD hwr hG hpa hbm
        (ih a ha _ hwa).2.2 (ih b hb _ hwb).2.1

end SymPlGH.Paper.Section14Record
