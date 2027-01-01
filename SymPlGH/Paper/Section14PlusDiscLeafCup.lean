module

public import SymPlGH.Paper.Section14PlusDiscLeafIdent
public import SymPlGH.Paper.Section14PlusDiscCupEntries

/-!
# The step of a cup of `D⁺` (Section 14.10, Lemma 14.47)

The node `.cup p` has the cup of the port of `p` as its expansion; its parts are the bend of the string `X` of `p` as its
disc, that disc alone as its construction (C1), and the cup of `X` as the local tensor in its port. Its letter entries
are the letters of the cup, at the three parts.

* `DiscInsE.cupEntX`: the entry of a cup through the cups placed later stays one entry, the cup keeping its shape;
* `BodyInsE.transportJ`: a history of a construction depends on its entries only through their joined paths, words and
  kinds (`entJoinEq`);
* `Record.hconv_of_bodyJ`: a construction (C1) that is its disc alone, its entries the disc entries under `[tens_l]`
  up to the split of the paths, is that disc at its place;
* `Record.nodeInvDisc_cup`: the cup against the bend with the cups placed later (`PlacedCup.chain`);
* `Record.nodeInvPort_cup`: the cup against the cups of its letters (`NodeSim.cup_letterMapD'`);
* `Record.seatStep_cup`: the step of the node.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Composite

open SymPlGH.Record.Direct SymPlGH SymPlGH.Evaluation.Odd.Record SymPlGH.NativeOwner
open SymPlGH.Paper.Section14Record

section Join

variable {W A : Type} {K : Kinds W A} {π : Type} {isDisc : π → Bool} {splitAt : ℕ → π → Option (π × π)}
  {cutAt : ℕ → ℕ → π → Option (π × π)}

/-- **Two entries with the same joined path, word and kind** (the position and the path inside the term joined). -/
def entJoinEq (a b : List Step × List W × (List Step × ℕ × π)) : Prop :=
  a.1 ++ a.2.2.1 = b.1 ++ b.2.2.1 ∧ a.2.1 = b.2.1 ∧ a.2.2.2 = b.2.2.2

theorem entJoinEq_refl (a : List Step × List W × (List Step × ℕ × π)) : entJoinEq a a := ⟨rfl, rfl, rfl⟩

theorem forall₂_entJoinEq_refl : ∀ (l : List (List Step × List W × (List Step × ℕ × π))),
    List.Forall₂ entJoinEq l l
  | [] => .nil
  | a :: l => .cons (entJoinEq_refl a) (forall₂_entJoinEq_refl l)

theorem forall₂_entJoin_mem {α β : Type} {R : α → β → Prop} : ∀ {l₁ : List α} {l₂ : List β}, List.Forall₂ R l₁ l₂ →
    ∀ b, b ∈ l₂ → ∃ a, a ∈ l₁ ∧ R a b
  | _, _, .nil, _, hb => by cases hb
  | _, _, .cons h hr, b, hb => by
      rcases List.mem_cons.mp hb with rfl | hb
      · exact ⟨_, List.mem_cons_self, h⟩
      · have ih := forall₂_entJoin_mem hr b hb
        exact ⟨ih.choose, List.mem_cons_of_mem _ ih.choose_spec.1, ih.choose_spec.2⟩

variable (K isDisc splitAt cutAt) in
/-- The moved entries of a construction depend on an entry only through its joined path, word and kind. -/
theorem bodyInsEnt_congr (B : Body W A) (n : ℕ) (X : List W) {a b : List Step × List W × (List Step × ℕ × π)}
    (h : entJoinEq a b) : bodyInsEnt K isDisc splitAt cutAt B n X a = bodyInsEnt K isDisc splitAt cutAt B n X b := by
  obtain ⟨h1, h2, h3⟩ := h
  simp only [bodyInsEnt, h1, h2, h3]

variable (K isDisc splitAt cutAt) in
theorem bodyInsEL_congr (B : Body W A) (n : ℕ) (X : List W) (k : List Step × ℕ × π)
    {E₁ E₂ : List (List Step × List W × (List Step × ℕ × π))} (h : List.Forall₂ entJoinEq E₁ E₂) :
    bodyInsEL K isDisc splitAt cutAt B n X k E₁ = bodyInsEL K isDisc splitAt cutAt B n X k E₂ := by
  unfold bodyInsEL
  congr 1
  induction h with
  | nil => rfl
  | cons hab _ ih => simp only [List.flatMap_cons, bodyInsEnt_congr K isDisc splitAt cutAt B n X hab, ih]

/-- **A history of a construction carried to entries with the same joined paths, words and kinds.** -/
theorem BodyInsE.transportJ {b B : Body W A} {E₀ EB : List (List Step × List W × (List Step × ℕ × π))}
    {σ : ℕ → ℕ} (h : BodyInsE K isDisc splitAt cutAt b E₀ B EB σ) :
    ∀ {E₁ : List (List Step × List W × (List Step × ℕ × π))}, List.Forall₂ entJoinEq E₀ E₁ →
      ∃ EB', BodyInsE K isDisc splitAt cutAt b E₁ B EB' σ ∧ List.Forall₂ entJoinEq EB EB' := by
  induction h with
  | refl => intro E₁ hj; exact ⟨E₁, .refl _ _, hj⟩
  | cup n X k _ hp hn hX ih =>
      intro E₁ hj
      obtain ⟨EB₁, h₁, hj₁⟩ := ih hj
      refine ⟨_, .cup n X k h₁ hp hn hX, ?_⟩
      rw [bodyInsEL_congr K isDisc splitAt cutAt _ n X k hj₁]
      exact forall₂_entJoinEq_refl _

/-- **The entry of a cup through the cups placed later**: an entry of a cup neither read as a whole disc nor split
stays one entry at the moved path, and the cup keeps its shape there, its places moved by the map of the later cups. -/
theorem DiscInsE.cupEntX {d F : Disc W A} {E E' : List (List Step × List W × (List Step × ℕ × π))} {σ : ℕ → ℕ}
    (hi : DiscInsE K isDisc splitAt cutAt d E F E' σ) (hv : d.Valid K) {p q : List Step} {w X : List W} {o : ℕ}
    {k : π} (he : (p, w, q, o, k) ∈ E) (hk : isDisc k = false) (hs : ∀ m, splitAt m k = none) {g : ℕ → ℕ}
    (hc : PlacedCup K d X (p ++ q) g) :
    ∃ p' q', (p', w, q', o, k) ∈ E' ∧ PlacedCup K F X (p' ++ q') (σ ∘ g) := by
  induction hi with
  | refl => exact ⟨p, q, he, hc⟩
  | cup n Y k0 hh hp hn _ ih =>
    rename_i F0 E0 E0' σ0 _
    obtain ⟨p', q', hm, hc'⟩ := ih he
    have hvF := hh.toAt.valid hv
    refine ⟨Disc.insT K F0 n Y (p' ++ q'), [], ?_, ?_⟩
    · refine List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨_, hm, ?_⟩)
      rw [insEnt_of_plain F0 n Y _ hk hs]
      exact List.mem_singleton_self _
    · rw [List.append_nil]
      exact PlacedCup.insertCup F0 n Y hc' hvF hp hn

/-- The parts of a disc of cups with cups placed in it are cups. -/
theorem DiscInsAt.parts_cups {d F : Disc W A} {σ : ℕ → ℕ} (h : DiscInsAt K d F σ)
    (hd : ∀ a ∈ (d.term K).parts, ∃ Y, a = K.cup Y) : ∀ a ∈ (F.term K).parts, ∃ Y, a = K.cup Y := by
  induction h with
  | refl => exact hd
  | cup n X _ _ _ _ ih =>
      intro a ha
      rcases (parts_insertCup_iff K _ n X a).mp ha with h | h
      · exact ih a h
      · exact ⟨X, h⟩

end Join

end SymPlGH.Paper.Section14Composite

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.Evaluation.Odd.Record SymPlGH.NativeOwner
open SymPlGH.Evaluation.Odd.Record.EvenProg (inPC outPC)
open SymPlGH.Paper.Section14Composite SymPlGH.Paper.Decorations SymPlGH.Decision.Even.Exist

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit} {r : Record}
  {leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature} {cands : Bool → List Letter}
  {ext : ExtLetterEs} {extMap : ℕ → ℕ → ℕ → List ℕ → ℕ × ℕ → Option (ℕ × ℕ)}
  {RT : RecordDatum P.L} {H : Type} [Group H] {T : LiftedLetters RT P.R.letters H} {d : ℕ}
  {code : RT.Perms ↪ Fin d} {act : H → RT.Perms → RT.Perms}
  {passes : ℕ → ℕ × Bool → ℕ × Bool → ℕ → Prop} {U : ℕ × ℕ → Prop}
  {yT yD : List (Fin d)} {Δr : Disc Letter (Section14Composite.Piece P)}
  {dimE : ℕ → ℕ} {wk : ℕ → Word} {m₀ : ℕ} {extCov : ℕ → ℕ → List ℕ → ℕ × ℕ → Prop}

set_option quotPrecheck false
set_option hygiene false

local notation "𝐖" => Cat.plusProgram r.program
local notation "𝐊" => plusKinds Cat r.program
local notation "𝐜𝐃" => flatten Cat r.program (Δr.term (𝐊))
local notation "𝐈" => inPC T P.X (𝐖)
local notation "𝐎" => outPC T P.X (𝐖)
local notation "𝐄" => (Record.letterEs' Cat K r leg cands ext r.rootNode 0).1
local notation "𝐌" => Record.letterMapD' Cat K r leg cands ext extMap 𝐜𝐃
local notation "𝐗" p => Cat.flatW (r.program.word p)

/-- **A construction (C1) that is its disc alone is that disc** at its place under `[tens_l]`: where every construction
of the node is its disc followed by nothing, and the construction entries of the node are its disc entries under
`[tens_l]` up to the split of the paths into positions and paths inside the terms. -/
theorem Record.hconv_of_bodyJ {i o : ℕ}
    (hb : ∀ bd, (Record.partsAt' Cat leg cands K r i).body = some bd →
      ∃ Δ, bd = .disc Δ .nil ∧ (Record.partsAt' Cat leg cands K r i).disc = some Δ)
    (hE : List.Forall₂ entJoinEq (Record.letterEs' Cat K r leg cands ext i o).2.1
      (prefL [Step.tens_l] (Record.letterEs' Cat K r leg cands ext i o).1)) :
    ∀ Pth Bimg Bpost σ E', Record.DLinkBody Cat K r leg cands ext Δr i o Pth Bimg Bpost σ E' →
      ∃ (F : Disc Letter (Section14Composite.Piece P)) (E'' : List LetterEntry), Bimg = .disc F .nil ∧
        Record.DLinkDisc Cat K r leg cands ext Δr i o (Pth ++ [Step.tens_l]) F σ E'' := by
  intro Pth Bimg Bpost σ E' hlink
  obtain ⟨b, hbd, ⟨Pd, q, lam, Bpre, hfam, rfl⟩, hh, hroot⟩ := hlink
  obtain ⟨Δ, rfl, hΔ⟩ := hb b hbd
  obtain ⟨EB', hh', hj⟩ := hh.transportJ hE
  obtain ⟨F, Ed', rfl, hF, rfl⟩ := BodyInsE.single rfl rfl hh'
  refine ⟨F, Ed', rfl, Δ, hΔ, ?_, hF, fun e he => ?_⟩
  · have hB := famDiscAtB_append_discT F Bpost Bpre
    have hBp : Bpre.append ((Body.disc F .nil).append Bpost) = Bpre.append (.disc F Bpost) := by
      simp [Body.append]
    rw [hBp] at hfam
    cases lam with
    | none =>
        have := FamDiscAt.trans' hfam (.body hB)
        simpa [List.append_assoc] using this
    | some l =>
        have := FamDiscAt.trans' hfam (.bodyL hB)
        simpa [List.append_assoc] using this
  · have hm := forall₂_entJoin_mem hj ([Step.tens_l] ++ e.1, e.2) (List.mem_map.mpr ⟨e, he, rfl⟩)
    have he1 := hm.choose_spec.1
    have hj1 : entJoinEq hm.choose ([Step.tens_l] ++ e.1, e.2) := hm.choose_spec.2
    obtain ⟨e0, he0, k1, k2, k3⟩ := hroot _ he1
    refine ⟨e0, he0, ?_, k2.trans hj1.2.1, k3.trans hj1.2.2⟩
    rw [k1, hj1.1]; simp

/-- **The expansion of a cup** is the cup of the port of its string. -/
theorem Record.xAt_cup {i o p : ℕ} (hw : WrapNodeAt Cat K r i o) (he : r.exprs[i]? = some (.cup p)) :
    Record.xAt Cat K r i = .cup (Cat.flatAddr r.program p, false) := by
  obtain ⟨c0, hc, -⟩ := hw
  obtain ⟨hi, he'⟩ := List.getElem?_eq_some_iff.mp he
  have hc' := hc
  rw [plusAt_eq _ _ _ _ _ hi, he'] at hc'
  simp only [PlusCatalogue.nodePlus, Option.some.injEq] at hc'
  simp [Record.xAt, hc, ← hc']

/-- **The parts of a cup**: the bend of its string, that disc alone, the cup of its string. -/
theorem Record.partsAt'_cup {i p : ℕ} (he : r.exprs[i]? = some (.cup p)) :
    Record.partsAt' Cat leg cands K r i =
      ⟨some (.bend (𝐗 p)), some (.disc (.bend (𝐗 p)) .nil), some (.atom ((𝐊).cup (𝐗 p)))⟩ := by
  obtain ⟨hi, he'⟩ := List.getElem?_eq_some_iff.mp he
  rw [partsAt'_eq_env Cat leg cands K r i hi, he',
    nodePartsWith_of_ne _ _ _ _ _ _ _ _ _ _ (by intro _ _ _ _ h; cases h)]
  rfl

/-- **The letter entries of a cup**: the letters of the cup at its three parts. -/
theorem Record.letterEs'_cup {i o p : ℕ} (he : r.exprs[i]? = some (.cup p)) :
    Record.letterEs' Cat K r leg cands ext i o =
      ([partL [] o (.cup (𝐗 p).length 0)], [partL [Step.tens_l] o (.cup (𝐗 p).length 0)],
        [partL [] o (.cup (𝐗 p).length 0)]) := by
  obtain ⟨hi, he'⟩ := List.getElem?_eq_some_iff.mp he
  rw [Record.letterEs', dite_eq_left_of_eq_true (eq_true hi)]
  simp only [he']

/-- The letters of the target of a cup: the letter `k` reads the letter `placedCupIdx n k` of the leaf. -/
theorem runTgt_cup_get {q : ℕ × Bool} {o k : ℕ} {x : (ℕ × ℕ) × Bool}
    (hx : (runTgt (𝐖) (CExpr.cup q : CExpr P.R.signature) o)[k]? = some x) :
    k < 2 * (portWordAt (𝐖) q).length ∧ x.1 = (o, placedCupIdx (portWordAt (𝐖) q).length k) := by
  generalize hn : (portWordAt (𝐖) q).length = n
  have hlen : (runTgt (𝐖) (CExpr.cup q : CExpr P.R.signature) o).length = 2 * n := by
    simp [runTgt, lettersAt, hn]; omega
  have hk : k < 2 * n := hlen ▸ (List.getElem?_eq_some_iff.mp hx).1
  refine ⟨hk, ?_⟩
  simp only [runTgt, hn] at hx
  by_cases h : k < n
  · rw [List.getElem?_append_left (by simpa [lettersAt] using h)] at hx
    simp only [lettersAt, List.getElem?_map, List.getElem?_range h, Option.map_some, Option.some.injEq] at hx
    subst hx
    simp [placedCupIdx, h]
  · rw [List.getElem?_append_right (by simpa [lettersAt] using h),
      List.getElem?_reverse (by simp [lettersAt]; omega)] at hx
    simp only [lettersAt, List.length_map, List.length_range, List.getElem?_map] at hx
    rw [List.getElem?_range (by omega), Option.map_some, Option.some.injEq] at hx
    subst hx
    simp only [placedCupIdx, h, ↓reduceIte, Prod.mk.injEq, true_and]
    omega


theorem placedCupIdx_lt {n k : ℕ} (hk : k < 2 * n) : placedCupIdx n k < n := by
  unfold placedCupIdx; split_ifs <;> omega

/-- **The step of a cup at its disc**: the cup of the port of its string against the bend of the string with the cups
placed later, each letter of the target read at the leaf of the nested cup of the letter through the moved root entry
of the cup, and joined to its place in the target of the disc (`PlacedCup.chain`). -/
theorem Record.nodeInvDisc_cup {i o p : ℕ} (hw : WrapNodeAt Cat K r i o) (he : r.exprs[i]? = some (.cup p))
    (hext : ∀ b oT tag args x y, extMap b oT tag args x = some y → extCov oT tag args x)
    (hap : 𝐄.Pairwise (CoverApart extCov)) (hact : ∀ t, act t 1 = 1) (hone : ∀ a, act 1 a = a)
    (hσ : ∀ a : Letter, T.σ (P.X.letterOf (dualLetter a)) = (T.σ (P.X.letterOf a))⁻¹)
    (hvR : Δr.Valid 𝐊) (hdR : PartsDen Cat r.program (Δr.term 𝐊))
    (HD : ValueHyps Cat dimE K wk m₀ leg r) (hnc : NoColourLegs Cat K r) (hrot : RotLaws Cat dimE K)
    (hS : SeamWiresExist Cat r.program cands) :
    Record.NodeInvDisc Cat K r leg cands ext extMap T code act 𝐈 𝐎 P.X passes U yT yD Δr i o := by
  intro iT vbT lT hT Pth F σ E' hl iD vbD lD hD hlT
  have hi : i < r.exprs.length := (List.getElem?_eq_some_iff.mp he).1
  have hx := Record.xAt_cup hw he
  obtain ⟨c0, hc0, -⟩ := hw
  have hlet := Record.nodeLetters_dLinkDisc (code := code) (hact := hact) (hone := hone) (hσ := hσ)
    HD hnc hrot hS hdR hi hc0 hl
  obtain ⟨hin, hout, Δ', hΔ', hinsAt, -, hlenT⟩ := hlet
  obtain ⟨Δ, hΔ, hfam, hins, hroot⟩ := hl
  rw [Record.partsAt'_cup he] at hΔ hΔ'
  cases hΔ
  cases hΔ'
  have hvF : F.Valid 𝐊 := FamDiscAt.valid hfam hvR
  have hdF : PartsDen Cat r.program (F.term 𝐊) := FamDiscAt.partsDen hfam hdR
  have hvB : (Disc.bend (A := Section14Composite.Piece P) (𝐗 p)).Valid 𝐊 :=
    ((Record.partsAt'_letters HD hnc hrot hS hi).1 _ (by rw [Record.partsAt'_cup he])).1
  have he0 : (([] : List Step), ([] : Word), ([] : List Step), o, LetterPart.cup (𝐗 p).length 0) ∈
      (Record.letterEs' Cat K r leg cands ext i o).1 := by
    rw [Record.letterEs'_cup he]; simp [partL]
  obtain ⟨p', q', hm, hpc⟩ := hins.cupEntX hvB he0 rfl (fun _ => rfl)
    (PlacedCup.bend (X := 𝐗 p) (g := id) (fun _ _ => rfl))
  obtain ⟨⟨pos, w0, q0, oT', kk⟩, hr0, hpe, -, hk0⟩ := hroot _ hm
  simp only [Prod.mk.injEq] at hpe hk0
  obtain ⟨hoo, rfl⟩ := hk0
  rw [hoo] at hr0
  have hsubF := famDiscAt_compressedSub (Cat := Cat) (r := r) hfam
  have hbase : compressedBase (𝐜𝐃) (pos ++ q0) 0 =
      compressedBase (flatten Cat r.program (F.term 𝐊)) (p' ++ q') (compressedBase (𝐜𝐃) Pth 0) := by
    rw [hpe]; exact compressedBase_append_of _ _ _ _ _ hsubF
  have hcups : ∀ a ∈ (F.term 𝐊).parts, ∃ Y, a = (𝐊).cup Y :=
    DiscInsAt.parts_cups hinsAt (fun a ha => ⟨𝐗 p, by simpa [Disc.term, Term.parts] using ha⟩)
  have hfree : OccFree (flatten Cat r.program (F.term 𝐊)) = true := occFree_flatten_of_cups _ hcups
  have hpF : PairsFree (F.term 𝐊) := by
    intro a ha hk
    obtain ⟨Y, rfl⟩ := hcups a ha
    simp [plusKinds] at hk
  have hn : (portWordAt (𝐖) (Cat.flatAddr r.program p, false)).length = (𝐗 p).length := by
    have h1 := hlenT o
    rw [hx] at h1
    simp only [runTgt, lettersAt, List.length_append, List.length_reverse, List.length_map, List.length_range,
      Disc.front, len_dualStr] at h1
    omega
  have hwb : WireBands T code act 𝐈 𝐎 P.X (𝐖) passes 1 (𝐜𝐃) yD lD (flatten Cat r.program (F.term 𝐊))
      (compressedBase (𝐜𝐃) Pth 0) vbD := hD.wireBands
  rw [hx] at hT hin hout ⊢
  refine ⟨?_, hin, hout⟩
  exact {
    src := fun j x hx' _ => by simp [runSrc] at hx'
    tgt := fun k x hx' hu => by
      obtain ⟨hk, hx1⟩ := runTgt_cup_get hx'
      rw [hn] at hk
      obtain ⟨z, hz, hmv⟩ := PlacedCup.chain hact hpc hvF hdF hpF hwb k hk
      refine ⟨z, by rw [← List.getElem?_map]; exact hz, ?_⟩
      rw [hx1, hn, letterMapD'_cup_apart hext hap hr0 hbase (Nat.zero_le _)
        (by have := placedCupIdx_lt hk; omega), Nat.sub_zero]
      exact hmv
    top := by
      rw [topCL_occFree code act 𝐈 𝐎 hact _ rfl, topCL_occFree code act 𝐈 𝐎 hact _ hfree]
    bands := fun i A B k a b hi => by simp [compPairs] at hi
    leaves := fun st x z hs hnb hlo hhi _ _ =>
      (noLeafStepAt hT.posAt (by simp [leavesFrom]) hs hnb hlo hhi).elim }

/-- **The step of a cup at the local tensor in its port**: the cup of the port of its string against the cups of the
letters of the string, through the root entry of the cup. -/
theorem Record.nodeInvPort_cup {i o p : ℕ} (hw : WrapNodeAt Cat K r i o) (he : r.exprs[i]? = some (.cup p))
    (hext : ∀ b oT tag args x y, extMap b oT tag args x = some y → extCov oT tag args x)
    (hap : 𝐄.Pairwise (CoverApart extCov)) (hact : ∀ t, act t 1 = 1)
    (HD : ValueHyps Cat dimE K wk m₀ leg r) (hnc : NoColourLegs Cat K r) (hrot : RotLaws Cat dimE K)
    (hS : SeamWiresExist Cat r.program cands) :
    Record.NodeInvPort Cat K r leg cands ext extMap T code act 𝐈 𝐎 P.X passes U yT yD Δr i o := by
  intro iT vbT lT hT Pth t hl iD vbD lD hD hlT
  have hi : i < r.exprs.length := (List.getElem?_eq_some_iff.mp he).1
  have hx := Record.xAt_cup hw he
  obtain ⟨c0, hc0, -⟩ := hw
  have hlet := Record.nodeLetters_dLinkPort (ext := ext) (Δr := Δr) (T := T) HD hnc hrot hS hi hc0 hl
  obtain ⟨ht, -, hent⟩ := hl
  rw [Record.partsAt'_cup he] at ht
  cases ht
  have hpd := (Record.partsAt'_letters HD hnc hrot hS hi).2.2 _ (by rw [Record.partsAt'_cup he])
  have hL : Cat.Listed (𝐗 p) := fun a ha =>
    (hpd.2.1.1 ((𝐊).cup (𝐗 p)) (by simp [Term.parts])).2.2 a (show a ∈ _ ++ _ from List.mem_append_left _ ha)
  have hlen2 := (Record.nodeLetters_port HD hnc hrot hS hi hc0 (by rw [Record.partsAt'_cup he])).2.2 o o
  obtain ⟨⟨pos, w, q, oT', kk⟩, he0, hpe, -, hk0⟩ :=
    hent (partL [] o (.cup (𝐗 p).length 0)) (by rw [Record.letterEs'_cup he]; simp)
  simp only [partL, List.append_nil, Prod.mk.injEq] at hpe hk0
  obtain ⟨hoo, rfl⟩ := hk0
  rw [hoo] at he0
  rw [hx] at hT hlet hlen2 ⊢
  have hn : (portWordAt (𝐖) (Cat.flatAddr r.program p, false)).length =
      (Section14Composite.leafPorts Cat r.program (𝐗 p)).length := by
    have h1 := hlen2.2
    simp only [runTgt, lettersAt, List.length_append, List.length_reverse, List.length_map, List.length_range,
      Term.tgt, plusKinds] at h1
    simp only [Section14Composite.leafPorts, List.length_map]
    simp [WordNode.dualWord] at h1
    omega
  exact ⟨NodeSim.cup_letterMapD' hext hap he0 (by rw [hpe]) (by simp [Section14Composite.leafPorts]) hT.posAt hD
    hact (bandIds_single Cat r.program _ hL) hn, hlet.1, hlet.2.1⟩

/-- **The step of a cup** `.cup p`, in the form of the seated matching of the root: its disc and its construction (the
disc alone) from the moved root entry of the cup, the local tensor in its port from the root entry of the cup. -/
theorem Record.seatStep_cup {seat : ℕ → ℕ → Prop}
    (hext : ∀ b oT tag args x y, extMap b oT tag args x = some y → extCov oT tag args x)
    (hap : 𝐄.Pairwise (CoverApart extCov)) (hact : ∀ t, act t 1 = 1) (hone : ∀ a, act 1 a = a)
    (hσ : ∀ a : Letter, T.σ (P.X.letterOf (dualLetter a)) = (T.σ (P.X.letterOf a))⁻¹)
    (hvR : Δr.Valid 𝐊) (hdR : PartsDen Cat r.program (Δr.term 𝐊))
    (HD : ValueHyps Cat dimE K wk m₀ leg r) (hnc : NoColourLegs Cat K r) (hrot : RotLaws Cat dimE K)
    (hS : SeamWiresExist Cat r.program cands) :
    ∀ i o p, WrapNodeAt Cat K r i o → r.exprs[i]? = some (.cup p) →
      (∀ a, a < i → ∀ o', WrapNodeAt Cat K r a o' → seat a o' →
        Record.NodeInv Cat K r leg cands ext extMap T code act 𝐈 𝐎 P.X passes U yT yD Δr a o') → seat i o →
      Record.NodeInv Cat K r leg cands ext extMap T code act 𝐈 𝐎 P.X passes U yT yD Δr i o := by
  intro i o p hw he _ _
  have hdisc : Record.NodeInvDisc Cat K r leg cands ext extMap T code act 𝐈 𝐎 P.X passes U yT yD Δr i o :=
    Record.nodeInvDisc_cup hw he hext hap hact hone hσ hvR hdR HD hnc hrot hS
  refine ⟨hdisc, Record.nodeInvBody_of_disc hact (blank_emptyId Cat r.program T) ?_ hdisc,
    Record.nodeInvPort_cup hw he hext hap hact HD hnc hrot hS⟩
  refine Record.hconv_of_bodyJ (fun bd hbd => ?_) ?_
  · rw [Record.partsAt'_cup he] at hbd ⊢
    cases hbd
    exact ⟨_, rfl, rfl⟩
  · rw [Record.letterEs'_cup he]
    exact .cons ⟨by simp [partL, prefL], rfl, rfl⟩ .nil

end SymPlGH.Paper.Section14Record
