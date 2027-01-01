module

public import SymPlGH.Paper.Section14PlusDiscLeafCup
public import SymPlGH.Paper.Section14PlusDiscReaderSeatK
public import SymPlGH.Paper.Section14PlusDiscReaderFixed
public import SymPlGH.Paper.Section14PlusDiscNodeDec
public import SymPlGH.Paper.Section14PlusDiscFamilySurfCore
public import SymPlGH.Paper.Section14PlusDetachedNodePlace

/-!
# The step of a fixed node of `D⁺` (Section 14.10, Lemma 14.47)

The nodes `.fixed t s g` and `.fixedMap t s g` have a local tensor `x` with its legs as their expansion; their parts
are the construction (C1) `x` followed by the legs `V` of its target (disc), that disc alone (construction) and `x`
(local tensor in the port), with one letter entry each, of the map of the kinds of `x`.

After the cups placed later, the disc is `x` followed by the legs with cups placed in them, with cups around
(`DiscInsAt.local_wrapDec`); the local tensor is at the path of its moved entry, the only place of `x` in the disc
(`Term.eq_of_sub_atom`, `count_parts_insertCup`). The letters of the target of `x` pass the legs to the target of the
disc (`IdSurfB.bodyInsAt`, `NodeSimS.absorbD`). The variables of `x` carry the same keys in both texts at every place
of the node: at the place of the seat (`Record.SeatK`) and, the root entry of the local tensor being one, at all
places; related variables have one value (`hkeyed`), so the two tuples agree there.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Composite

open SymPlGH.Record.Direct SymPlGH SymPlGH.Evaluation.Odd.Record SymPlGH.NativeOwner
open SymPlGH.Paper.Section14Record

section Count

variable {W A : Type} [DecidableEq A]

/-- **A part occurring once stands at one path.** -/
theorem Term.eq_of_sub_atom : ∀ (t : Term W A) (p q : List Step) (a : A), t.sub p = some (.atom a) →
    t.sub q = some (.atom a) → t.parts.count a ≤ 1 → p = q
  | .atom _, [], [], _, _, _, _ => rfl
  | .atom _, [], _ :: _, _, _, h, _ => by simp [Term.sub] at h
  | .atom _, _ :: _, _, _, h, _, _ => by simp [Term.sub] at h
  | .ident _, [], _, _, h, _, _ => by simp [Term.sub] at h
  | .ident _, _ :: _, _, _, h, _, _ => by simp [Term.sub] at h
  | .comp _ _, [], _, _, h, _, _ => by simp [Term.sub] at h
  | .comp _ _, _ :: _, [], _, _, h, _ => by simp [Term.sub] at h
  | .tensor _ _, [], _, _, h, _, _ => by simp [Term.sub] at h
  | .tensor _ _, _ :: _, [], _, _, h, _ => by simp [Term.sub] at h
  | .comp f g, s₁ :: p, s₂ :: q, a, hp, hq, hc => by
      have hcf : f.parts.count a + g.parts.count a ≤ 1 := by simpa [Term.parts, List.count_append] using hc
      have mf : ∀ r, f.sub r = some (.atom a) → 0 < f.parts.count a := fun r h =>
        List.count_pos_iff.mpr (Term.parts_of_sub f r _ h a (by simp [Term.parts]))
      have mg : ∀ r, g.sub r = some (.atom a) → 0 < g.parts.count a := fun r h =>
        List.count_pos_iff.mpr (Term.parts_of_sub g r _ h a (by simp [Term.parts]))
      cases s₁ <;> cases s₂ <;> simp only [Term.sub] at hp hq <;> first
        | (exact absurd hp (by simp)) | (exact absurd hq (by simp))
        | (rw [Term.eq_of_sub_atom f p q a hp hq (by omega)])
        | (rw [Term.eq_of_sub_atom g p q a hp hq (by omega)])
        | (have := mf _ hp; have := mg _ hq; omega)
        | (have := mg _ hp; have := mf _ hq; omega)
  | .tensor f g, s₁ :: p, s₂ :: q, a, hp, hq, hc => by
      have hcf : f.parts.count a + g.parts.count a ≤ 1 := by simpa [Term.parts, List.count_append] using hc
      have mf : ∀ r, f.sub r = some (.atom a) → 0 < f.parts.count a := fun r h =>
        List.count_pos_iff.mpr (Term.parts_of_sub f r _ h a (by simp [Term.parts]))
      have mg : ∀ r, g.sub r = some (.atom a) → 0 < g.parts.count a := fun r h =>
        List.count_pos_iff.mpr (Term.parts_of_sub g r _ h a (by simp [Term.parts]))
      cases s₁ <;> cases s₂ <;> simp only [Term.sub] at hp hq <;> first
        | (exact absurd hp (by simp)) | (exact absurd hq (by simp))
        | (rw [Term.eq_of_sub_atom f p q a hp hq (by omega)])
        | (rw [Term.eq_of_sub_atom g p q a hp hq (by omega)])
        | (have := mf _ hp; have := mg _ hq; omega)
        | (have := mg _ hp; have := mf _ hq; omega)

variable (K : Kinds W A)

mutual
/-- **A cup placed in a front keeps the number of occurrences of every other part.** -/
theorem count_parts_insertCup : ∀ (Δ : Disc W A) (n : ℕ) (Xw : List W) (a : A), a ≠ K.cup Xw →
    (Disc.term K (Δ.insertCup K n Xw)).parts.count a = (Disc.term K Δ).parts.count a
  | .local p lam b, n, Xw, a, ha => by
      have ih := count_parts_body_insertCup b n Xw a ha
      simp only [Disc.insertCup]
      split_ifs <;> cases lam <;> (simp_all [Disc.term, Body.term, Term.parts, List.count_append, List.count_cons, Ne.symm ha]) <;> omega
  | .wrap p Y chi d, n, Xw, a, ha => by
      have ih := count_parts_insertCup d (n - Y.length) Xw a ha
      simp only [Disc.insertCup]
      split_ifs <;> (simp_all [Disc.term, Body.term, Term.parts, List.count_append, List.count_cons, Ne.symm ha]) <;> omega
  | .bend Y, n, Xw, a, ha => by
      simp only [Disc.insertCup]
      split_ifs <;> (simp_all [Disc.term, Body.term, Term.parts, List.count_append, List.count_cons, Ne.symm ha]) <;> omega
  | .pairing d L Y R pp, n, Xw, a, ha => by
      have ih := count_parts_insertCup d n Xw a ha
      have ih' := count_parts_insertCup d (n + 2 * Y.length) Xw a ha
      simp only [Disc.insertCup]
      split_ifs <;> (simp_all [Disc.term, Body.term, Term.parts, List.count_append, List.count_cons, Ne.symm ha]) <;> omega
  | .bendFront q d Y, n, Xw, a, ha => by
      have ih := count_parts_insertCup d n Xw a ha
      simp only [Disc.insertCup]
      split_ifs <;> (simp_all [Disc.term, Body.term, Term.parts, List.count_append, List.count_cons, Ne.symm ha]) <;> omega

theorem count_parts_body_insertCup : ∀ (b : Body W A) (n : ℕ) (Xw : List W) (a : A), a ≠ K.cup Xw →
    (Body.term K (b.insertCup K n Xw)).parts.count a = (Body.term K b).parts.count a
  | .nil, n, Xw, a, ha => by simp_all [Body.insertCup, Body.term, Disc.term, Term.parts, List.count_cons, Ne.symm ha]
  | .disc d r, n, Xw, a, ha => by
      have ih := count_parts_insertCup d n Xw a ha
      have ih' := count_parts_body_insertCup r (n - (Disc.front K d).length) Xw a ha
      simp only [Body.insertCup]
      split_ifs <;> (simp_all [Body.term, Term.parts, List.count_append]) <;> omega
  | .leg w r, n, Xw, a, ha => by
      have ih := count_parts_body_insertCup r (n - w.length) Xw a ha
      simp only [Body.insertCup]
      split_ifs <;> (simp_all [Body.term, Disc.term, Term.parts, List.count_append, List.count_cons, Ne.symm ha]) <;> omega
end

variable {K}

/-- The cups placed in allowed places keep the number of occurrences of a part that is no cup. -/
theorem DiscInsAt.count_parts {d F : Disc W A} {σ : ℕ → ℕ} (h : DiscInsAt K d F σ) {a : A}
    (ha : ∀ Y, a ≠ K.cup Y) : (F.term K).parts.count a = (d.term K).parts.count a := by
  induction h with
  | refl => rfl
  | cup n X _ _ _ _ ih => rw [count_parts_insertCup K _ n X a (ha X), ih]

end Count

section Surf

variable {W A : Type} {K : Kinds W A}

/-- **A letter of an identity of legs through the cups placed later**: it stays a letter of an identity of legs, its
place in the front moved by the map of the cups, its place in the source kept. -/
theorem IdSurfB.bodyInsAt {b B : Body W A} {σ : ℕ → ℕ} (h : BodyInsAt K b B σ) {P : List Step} {j k kS : ℕ}
    (hs : IdSurfB K b P j k kS) : ∃ P' j', IdSurfB K B P' j' (σ k) kS := by
  induction h with
  | refl => exact ⟨P, j, hs⟩
  | cup n X _ hp hn _ ih =>
      obtain ⟨P', j', h'⟩ := ih
      have ht := h'.insert n X hp hn
      rcases hsd : Body.insId K _ n X P' with _ | ⟨Pl, Pr, m⟩
      · rw [hsd] at ht
        exact ⟨_, _, ht⟩
      · rw [hsd] at ht
        rcases ht with ⟨-, h2⟩ | ⟨-, h2⟩
        · exact ⟨_, _, h2⟩
        · exact ⟨_, _, h2⟩

end Surf

end SymPlGH.Paper.Section14Composite

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.Evaluation.Odd.Record SymPlGH.NativeOwner
open SymPlGH.Evaluation.Odd.Record.EvenProg (inPC outPC)
open SymPlGH.Paper.Section14Composite SymPlGH.Paper.Decorations SymPlGH.Decision.Even.Exist

section Absorb

variable {P : PlusData} {Cat : PlusCatalogue P} {ws : WordProgram}
  {RT : RecordDatum P.L} {H : Type} [Group H] {T : LiftedLetters RT P.R.letters H} {d : ℕ}
  {code : RT.Perms ↪ Fin d} {act : H → RT.Perms → RT.Perms}
  {inProgram outP : CExpr P.R.signature → H} {X : CompressedExpansion P.R.signature}
  {passes : ℕ → ℕ × Bool → ℕ × Bool → ℕ → Prop} {lm : ℕ × ℕ → ℕ × ℕ} {U : ℕ × ℕ → Prop}
  {c c' f f' g' : CExpr P.R.signature} {y y' : List (Fin d)} {σ : ℕ → ℕ} {o o' vb vb' : ℕ} {l l' : H}

/-- **A part followed by wires without occurrences on the side of `cD`**: from the exact simulation of `f` by `f'`, the
simulation of `f` by `f' ; g'` up to `σ`, where the letter `k` of the source of `g'` and the letter `σ k` of its target
are one letter (the wires of `g'` carry the target of `f'` to the target of the whole). -/
theorem NodeSimS.absorbD
    (hf : NodeSim T code act inProgram outP X ws passes lm U c c' y y' f f' o o' vb vb' l l')
    (hw : WireBands T code act inProgram outP X ws passes 1 c' y' l' (.comp f' g') o' vb')
    (hact : ∀ t, act t 1 = 1) (hact1 : ∀ a, act 1 a = a) (hfree : OccFree g' = true) (hout : outP f' = outP g')
    (hthr : ∀ k < (runTgt ws f o).length, ∃ z, ((runSrc ws g' (o' + leafCount f'))[k]?).map Prod.fst = some z ∧
      ((runTgt ws g' (o' + leafCount f'))[σ k]?).map Prod.fst = some z) :
    NodeSimS T code act inProgram outP X ws passes lm U c c' y y' σ f (.comp f' g') o o' vb vb' l l' where
  src j x hx hu := hf.src j x hx hu
  tgt k x hx hu := by
    obtain ⟨a', ha', hxa⟩ := hf.tgt k x hx hu
    have hk : k < (runTgt ws f o).length := (List.getElem?_eq_some_iff.mp hx).1
    obtain ⟨z, hzs, hzt⟩ := hthr k hk
    have hb := hw.here (k := k) (a := a') (b := z) (by rw [List.getElem?_map]; exact ha')
      (by rw [List.getElem?_map]; exact hzs)
    rw [movesPerm_srcMoves_occFree T code act inProgram outP X ws hact g' hfree] at hb
    exact ⟨z, hzt, hxa.trans_one_left hb⟩
  top := by
    rw [topCL_comp_free_right code act inProgram outP hact1 hact f' g' hfree hout]
    simp only [nVars, CExpr.varKinds, List.length_append, List.take_take, min_eq_left (Nat.le_add_right _ _)]
    exact hf.top
  bands := hf.bands
  leaves := hf.leaves

end Absorb

end SymPlGH.Paper.Section14Record

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.Evaluation.Odd.Record SymPlGH.NativeOwner
open SymPlGH.Evaluation.Odd.Record.EvenProg (inPC outPC)
open SymPlGH.Paper.Section14Composite SymPlGH.Paper.Decorations SymPlGH.Decision.Even.Exist

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit} {r : Record} {cands : Bool → List Letter}
  {ext : ExtLetterEs} {extMap : ℕ → ℕ → ℕ → List ℕ → ℕ × ℕ → Option (ℕ × ℕ)}
  {RT : RecordDatum P.L} {H : Type} [Group H] {T : LiftedLetters RT P.R.letters H} {d : ℕ}
  {code : RT.Perms ↪ Fin d} {act : H → RT.Perms → RT.Perms}
  {passes : ℕ → ℕ × Bool → ℕ × Bool → ℕ → Prop} {U : ℕ × ℕ → Prop}
  {yT yD : List (Fin d)} {Δr : Disc Letter (Section14Composite.Piece P)}
  {dimE : ℕ → ℕ} {wk : ℕ → Word} {m₀ : ℕ} {extCov : ℕ → ℕ → List ℕ → ℕ × ℕ → Prop}
  {kD : List PlusVarKey} {rotD : ℕ → ℕ → ℕ → ℕ → ℕ → List PlusVarKey → List PlusVarKey}

set_option quotPrecheck false
set_option hygiene false

local notation "rleg" => Cat.stdLegS r.program (Record.fwdOut Cat K r) (Record.runStarts Cat K r)
local notation "𝐋" => Record.discLeg Cat K r
local notation "𝐤𝐩" => Record.keyPartsAt Cat K cands r rotD
local notation "𝐖" => Cat.plusProgram r.program
local notation "𝐊" => plusKinds Cat r.program
local notation "𝐜𝐃" => flatten Cat r.program (Δr.term (𝐊))
local notation "𝐈" => inPC T P.X (𝐖)
local notation "𝐎" => outPC T P.X (𝐖)
local notation "𝐄" => (Record.letterEs' Cat K r 𝐋 cands ext r.rootNode 0).1
local notation "𝐌" => Record.letterMapD' Cat K r 𝐋 cands ext extMap 𝐜𝐃
local notation "𝐱" i => Record.xAt Cat K r i
local notation "𝐤𝐓" => Record.textKeys Cat K (rotTextKeys Cat r.program (r.exprLegs K)) r

/-- **A fixed node**: its parts those of its local tensor `xAt i` with its legs, its letter entries those of the map
of the kinds of the local tensor in its three parts, the keys of its three parts the keys of its expansion, as many as
its variables, and its local tensor a composite (no selection after an occurrence). -/
theorem Record.fixed_facts {i o t : ℕ} {s g : List ℕ} {e : ENode} (hw : WrapNodeAt Cat K r i o) (he : r.exprs[i]? = some e)
    (hfe : e = .fixed t s g ∨ e = .fixedMap t s g) :
    ∃ U' V' : Word, Record.partsAt' Cat 𝐋 cands K r i = localParts (𝐱 i) U' V' ∧
      Record.letterEs' Cat K r 𝐋 cands ext i o =
        ([partL [Step.compL] o (.loc (leafCount (𝐱 i)))],
          [partL [Step.tens_l, Step.compL] o (.loc (leafCount (𝐱 i)))],
          [partL [] o (.loc (leafCount (𝐱 i)))]) ∧
      ((𝐤𝐩 i).disc = Record.envTR Cat K r i ∧ (𝐤𝐩 i).body = Record.envTR Cat K r i ∧
        (𝐤𝐩 i).port = Record.envTR Cat K r i) ∧
      (Record.envTR Cat K r i).length = nVars (𝐱 i) ∧ ∀ f, selAfterOcc f (𝐱 i) = false := by
  obtain ⟨c, hc, -⟩ := hw
  obtain ⟨hi, he'⟩ := List.getElem?_eq_some_iff.mp he
  obtain ⟨env, henv, hkey⟩ := Record.envTR_node (Cat := Cat) (K := K) (r := r) hi
  have hxi : Record.xAt Cat K r i = c := Record.xAt_of_plusAt hc
  have hpl := hc
  rw [plusAt_eq _ _ _ _ _ hi] at hpl
  have hne : ∀ tR tL j k, e ≠ .rotMap tR tL j k := by
    rcases hfe with rfl | rfl <;> intro _ _ _ _ h <;> cases h
  have hleg : ∀ j o a, (rleg) i j o a = 𝐋 i j o a := runLeg_eq_discLeg_of_ne he hne
  rw [he'] at hpl hkey
  rcases hfe with rfl | rfl
  all_goals
    simp only [PlusCatalogue.nodePlus] at hpl
    have hocc : Cat.occSelAt r.program 𝐋 i 0 (Cat.fixed t (legWord r.program s) (legWord r.program g))
        (Cat.flatW (legWord r.program s)) (Cat.flatW (legWord r.program g)) = some c := by
      rw [← hpl]; unfold PlusCatalogue.occSelAt; exact (occAt_congr_leg Cat r.program i hleg 0 _ _ _).symm
    refine ⟨Cat.flatW (legWord r.program s), Cat.flatW (legWord r.program g), ?_, ?_, ?_, ?_, ?_⟩
    · rw [partsAt'_eq_env Cat 𝐋 cands K r i hi, he', nodePartsWith_of_ne _ _ _ _ _ _ _ _ _ _ (by intro _ _ _ _ h; cases h)]
      simp only [nodeParts, hocc, hxi]
    · rw [Record.letterEs', dite_eq_left_of_eq_true (eq_true hi)]
      simp [he']
    · have hk := Record.keyPartsAt_eq (Cat := Cat) (K := K) (cands := cands) (r := r) (rotD := rotD) he
      simp only [nodeDiscKeys] at hk
      rw [hk, hkey]
      simp [nodeTextKeys, occKeys_congr_reader (fun o a => hleg 0 o a)]
    · rw [hxi]; exact Record.envTR_count hc
    · intro f
      unfold PlusCatalogue.occSelAt PlusCatalogue.occAt at hocc
      obtain ⟨k, -, hk⟩ := Option.map_eq_some_iff.mp hocc
      rw [hxi, ← hk]
      cases f <;> rfl


theorem nVars_idPorts' (ps : List (ℕ × Bool)) : nVars (Cat.idPorts r.program ps) = 0 := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
      cases ps with
      | nil => rfl
      | cons q qs =>
          show nVars (CExpr.tensor (.identity p) (Cat.idPorts r.program (q :: qs))) = 0
          simp only [nVars, CExpr.varKinds, List.length_append] at ih ⊢
          simpa using ih

/-- **The keys at the local tensor of a fixed node, from a seat**: the root entry of its local tensor, at whose place
in the disc of the root the variables carry the keys of the node. -/
theorem Record.fixed_seat_keys (code : RT.Perms ↪ Fin d) {i o : ℕ} {U' V' : Word} (hi : i < r.exprs.length)
    {c : CExpr P.R.signature} (hc : r.plusAt Cat (rleg) K i = some c)
    (hparts : Record.partsAt' Cat 𝐋 cands K r i = localParts (𝐱 i) U' V')
    (hE : Record.letterEs' Cat K r 𝐋 cands ext i o =
      ([partL [Step.compL] o (.loc (leafCount (𝐱 i)))],
        [partL [Step.tens_l, Step.compL] o (.loc (leafCount (𝐱 i)))],
        [partL [] o (.loc (leafCount (𝐱 i)))]))
    (hkeq : (𝐤𝐩 i).disc = Record.envTR Cat K r i ∧ (𝐤𝐩 i).body = Record.envTR Cat K r i ∧
        (𝐤𝐩 i).port = Record.envTR Cat K r i)
    (hact : ∀ t, act t 1 = 1) (hone : ∀ a, act 1 a = a)
    (hσ : ∀ a : Letter, T.σ (P.X.letterOf (dualLetter a)) = (T.σ (P.X.letterOf a))⁻¹)
    (hdR : PartsDen Cat r.program (Δr.term 𝐊))
    (HD : ValueHyps Cat dimE K wk m₀ 𝐋 r) (hnc : NoColourLegs Cat K r) (hrot : RotLaws Cat dimE K)
    (hS : SeamWiresExist Cat r.program cands)
    (hs : Record.ReaderSeat Cat K r 𝐋 cands ext Δr kD 𝐤𝐩 i o) :
    ∃ e0 ∈ 𝐄, e0.2.2.2 = (o, .loc (leafCount (𝐱 i))) ∧
      ∀ iD vbD, PosAt (𝐜𝐃) (𝐱 i) (compressedBase (𝐜𝐃) (e0.1 ++ e0.2.2.1) 0) iD vbD →
        KeysAt kD vbD (Record.envTR Cat K r i) := by
  have hΔx : nVars (flatten Cat r.program (Disc.term 𝐊
      (Disc.local U' (some (.atom (localPiece (𝐱 i) U' V'))) (.leg V' .nil)))) = nVars (𝐱 i) := by
    simp only [Disc.term, Body.term, flatten, localPiece, nVars, CExpr.varKinds, List.length_append]
    have h1 := nVars_idPorts' (Cat := Cat) (r := r) (Section14Composite.leafPorts Cat r.program V')
    have h2 := nVars_idPorts' (Cat := Cat) (r := r) (Section14Composite.leafPorts Cat r.program [])
    simp only [nVars] at h1 h2
    omega
  rcases hs with ⟨Pth, F, σ, E', hl, hd⟩ | ⟨Pth, Bi, Bp, σ, E', hl, hd⟩ | ⟨Pth, t, hl, hd⟩
  · -- a seat of the disc
    have hlet := Record.nodeLetters_dLinkDisc (code := code) (T := T) (hact := hact) (hone := hone) (hσ := hσ)
      HD hnc hrot hS hdR hi hc hl
    obtain ⟨-, -, Δ', hΔ', -, hag, -⟩ := hlet
    obtain ⟨Δ, hΔ, hfam, hh, hroot⟩ := hl
    rw [hparts] at hΔ hΔ'
    simp only [localParts, Option.some.injEq] at hΔ hΔ'
    subst hΔ hΔ'
    have hcF : nVars (flatten Cat r.program (F.term 𝐊)) = nVars (𝐱 i) := by
      rw [← hΔx]; simp only [nVars]; rw [← hag.vars]
    rw [hE] at hh
    obtain ⟨e', he', hk', ha'⟩ := discInsE_loc_atom Cat r hh (List.mem_singleton_self _) rfl
      (a := localPiece (𝐱 i) U' V') (by simp [partL, Disc.term, Term.sub])
    obtain ⟨e0, he0, hp0, -, hk0⟩ := hroot e' he'
    have hc' : compressedSub (𝐜𝐃) Pth = some (flatten Cat r.program (F.term (𝐊))) :=
      compressedSub_flatten (FamDiscAt.sub hfam)
    have hq : compressedSub (flatten Cat r.program (F.term (𝐊))) (e'.1 ++ e'.2.2.1) = some (𝐱 i) := by
      simpa [flatten, localPiece] using compressedSub_flatten (Cat := Cat) (ws := r.program) ha'
    refine ⟨e0, he0, by rw [hk0, hk']; rfl, fun iD vbD hx => ?_⟩
    obtain ⟨iF, vbF, hpF⟩ := posAt_of_compressedSub hc'
    obtain ⟨iD', hpx⟩ := posAt_along _ _ _ _ iF vbF hpF hq
    rw [vbAlong_eq_zero_of_count hq hcF.le, Nat.add_zero] at hpx
    have hb : compressedBase (𝐜𝐃) (e0.1 ++ e0.2.2.1) 0 =
        compressedBase (flatten Cat r.program (F.term (𝐊))) (e'.1 ++ e'.2.2.1) (compressedBase (𝐜𝐃) Pth 0) := by
      rw [hp0]; exact compressedBase_append_of _ _ _ _ _ hc'
    rw [PosAt.vb_eq_of_leaf hx hpx hb, ← hkeq.1]
    exact hd iF vbF hpF
  · -- a seat of the construction
    have hlet := Record.nodeLetters_dLinkBody (code := code) (T := T) (hact := hact) (hone := hone) (hσ := hσ)
      HD hnc hrot hS hdR hi hc hl
    obtain ⟨-, -, b', hb', -, hag, -⟩ := hlet
    have hc' := Record.dLinkBody_sub hl
    obtain ⟨b, hb, -, hh, hroot⟩ := hl
    rw [hparts] at hb hb'
    simp only [localParts, Option.some.injEq] at hb hb'
    subst hb hb'
    have hcB : nVars (flatten Cat r.program (Bi.term 𝐊)) = nVars (𝐱 i) := by
      rw [← hΔx]; simp only [nVars]; rw [← hag.vars]
      simp only [Body.term, flatten, CExpr.varKinds, List.length_append]
      have h2 := nVars_idPorts' (Cat := Cat) (r := r) (Section14Composite.leafPorts Cat r.program [])
      simp only [nVars] at h2
      omega
    rw [hE] at hh
    obtain ⟨e', he', hk', ha'⟩ := bodyInsE_loc_atom Cat r hh (List.mem_singleton_self _) rfl
      (a := localPiece (𝐱 i) U' V') (by simp [partL, Body.term, Disc.term, Term.sub])
    obtain ⟨e0, he0, hp0, -, hk0⟩ := hroot e' he'
    obtain ⟨ha2, hv2⟩ := body_append_atom Cat r Bi Bp _ _ ha'
    have hq : compressedSub (flatten Cat r.program ((Bi.append Bp).term (𝐊))) (e'.1 ++ e'.2.2.1) =
        some (𝐱 i) := by
      simpa [flatten, localPiece] using compressedSub_flatten (Cat := Cat) (ws := r.program) ha2
    have hq1 : compressedSub (flatten Cat r.program (Bi.term (𝐊))) (e'.1 ++ e'.2.2.1) = some (𝐱 i) := by
      simpa [flatten, localPiece] using compressedSub_flatten (Cat := Cat) (ws := r.program) ha'
    have hz : vbAlong (flatten Cat r.program ((Bi.append Bp).term (𝐊))) (e'.1 ++ e'.2.2.1) = 0 := by
      rw [hv2]; exact vbAlong_eq_zero_of_count hq1 hcB.le
    refine ⟨e0, he0, by rw [hk0, hk']; rfl, fun iD vbD hx => ?_⟩
    obtain ⟨iF, vbF, hpF⟩ := posAt_of_compressedSub hc'
    obtain ⟨iD', hpx⟩ := posAt_along _ _ _ _ iF vbF hpF hq
    rw [hz, Nat.add_zero] at hpx
    have hb : compressedBase (𝐜𝐃) (e0.1 ++ e0.2.2.1) 0 =
        compressedBase (flatten Cat r.program ((Bi.append Bp).term (𝐊))) (e'.1 ++ e'.2.2.1)
          (compressedBase (𝐜𝐃) Pth 0) := by
      rw [hp0]; exact compressedBase_append_of _ _ _ _ _ hc'
    rw [PosAt.vb_eq_of_leaf hx hpx hb, ← hkeq.2.1]
    exact hd iF vbF hpF
  · -- a seat of the local tensor in the port
    obtain ⟨ht, hkept, hroot⟩ := hl
    rw [hparts] at ht
    simp only [localParts, Option.some.injEq] at ht
    subst ht
    rw [hE] at hroot
    obtain ⟨e0, he0, hp0, -, hk0⟩ := hroot _ (List.mem_singleton_self _)
    refine ⟨e0, he0, by rw [hk0]; rfl, fun iD vbD hx => ?_⟩
    rw [← hkeq.2.2]
    refine hd iD vbD ?_
    simpa [flatten, localPiece, partL, hp0] using hx


/-- **The values of the variables of the local tensor of a fixed node agree at every place of the node**: at a seat
the variables carry the keys of the node in both texts (`Record.SeatK`), the root entry of the local tensor is one, and
related variables have one value (`hkeyed`). -/
theorem Record.fixed_seg (code : RT.Perms ↪ Fin d) {i o t : ℕ} {s g : List ℕ} {e : ENode}
    (hw : WrapNodeAt Cat K r i o) (he : r.exprs[i]? = some e) (hfe : e = .fixed t s g ∨ e = .fixedMap t s g)
    (hext : ∀ b oT tag args x y, extMap b oT tag args x = some y → extCov oT tag args x)
    (hap : 𝐄.Pairwise (CoverApart extCov)) (hact : ∀ t, act t 1 = 1) (hone : ∀ a, act 1 a = a)
    (hσ : ∀ a : Letter, T.σ (P.X.letterOf (dualLetter a)) = (T.σ (P.X.letterOf a))⁻¹)
    (hdR : PartsDen Cat r.program (Δr.term 𝐊))
    (HD : ValueHyps Cat dimE K wk m₀ 𝐋 r) (hnc : NoColourLegs Cat K r) (hrot : RotLaws Cat dimE K)
    (hS : SeamWiresExist Cat r.program cands)
    (hkeyed : ∀ vT vD : ℕ, (𝐤𝐓)[vT]? = kD[vD]? → ((𝐤𝐓)[vT]?).isSome → yT[vT]? = yD[vD]?)
    (hs : Record.SeatK Cat K r cands ext Δr kD rotD i o)
    {e0 : LetterEntry} (he0 : e0 ∈ 𝐄) (hk0 : e0.2.2.2 = (o, .loc (leafCount (𝐱 i))))
    {iT vbT iD vbD : ℕ} (hT : PosAt (Record.plusD Cat K r) (𝐱 i) o iT vbT)
    (hD : PosAt (𝐜𝐃) (𝐱 i) (compressedBase (𝐜𝐃) (e0.1 ++ e0.2.2.1) 0) iD vbD) :
    (yT.drop vbT).take (nVars (𝐱 i)) = (yD.drop vbD).take (nVars (𝐱 i)) := by
  have hi : i < r.exprs.length := (List.getElem?_eq_some_iff.mp he).1
  have hF := Record.fixed_facts (cands := cands) (ext := ext) (rotD := rotD) hw he hfe
  obtain ⟨U', V', hF'⟩ := hF
  have hparts := hF'.1
  have hE := hF'.2.1
  have hkeq := hF'.2.2.1
  have hcnt := hF'.2.2.2.1
  obtain ⟨c, hc, -⟩ := hw
  rcases hs.1 with hs1 | hnv
  · obtain ⟨e1, he1, hk1, hkeys⟩ := Record.fixed_seat_keys (T := T) code hi hc hparts hE hkeq hact hone hσ hdR
      HD hnc hrot hS hs1
    have hcov : ∀ e', e'.2.2.2 = (o, .loc (leafCount (𝐱 i))) → entryCovers extCov e' (o, 0) := by
      intro e' hk
      unfold entryCovers
      rw [hk]
      have := leafCount_pos (Record.xAt Cat K r i)
      simp only
      omega
    have heq : e0 = e1 := eq_of_pairwise_apart hap he0 he1 (hcov e0 hk0) (hcov e1 hk1)
    subst heq
    exact detSeg_of_keys hkeyed (Record.TPart.all hs.2 iT vbT hT) (hkeys iD vbD hD) hcnt
  · have h0 : nVars (𝐱 i) = 0 := by simp only [nVars, hnv, List.length_nil]
    rw [h0]; rfl

/-- **The step of a fixed node at the local tensor in its port**: the local tensor against itself, through its root
entry (`NodeSim.loc_letterMapD'`). -/
theorem Record.nodeInvPort_fixed {i o t : ℕ} {s g : List ℕ} {e : ENode}
    (hw : WrapNodeAt Cat K r i o) (he : r.exprs[i]? = some e) (hfe : e = .fixed t s g ∨ e = .fixedMap t s g)
    (hext : ∀ b oT tag args x y, extMap b oT tag args x = some y → extCov oT tag args x)
    (hap : 𝐄.Pairwise (CoverApart extCov)) (hact : ∀ t, act t 1 = 1) (hone : ∀ a, act 1 a = a)
    (hσ : ∀ a : Letter, T.σ (P.X.letterOf (dualLetter a)) = (T.σ (P.X.letterOf a))⁻¹)
    (hdR : PartsDen Cat r.program (Δr.term 𝐊))
    (HD : ValueHyps Cat dimE K wk m₀ 𝐋 r) (hnc : NoColourLegs Cat K r) (hrot : RotLaws Cat dimE K)
    (hS : SeamWiresExist Cat r.program cands)
    (hkeyed : ∀ vT vD : ℕ, (𝐤𝐓)[vT]? = kD[vD]? → ((𝐤𝐓)[vT]?).isSome → yT[vT]? = yD[vD]?)
    (hs : Record.SeatK Cat K r cands ext Δr kD rotD i o) :
    Record.NodeInvPort Cat K r 𝐋 cands ext extMap T code act 𝐈 𝐎 P.X passes U yT yD Δr i o := by
  intro iT vbT lT hT Pth tp hl iD vbD lD hD hlT
  have hi : i < r.exprs.length := (List.getElem?_eq_some_iff.mp he).1
  have hF := Record.fixed_facts (cands := cands) (ext := ext) (rotD := rotD) hw he hfe
  obtain ⟨U', V', hF'⟩ := hF
  have hparts := hF'.1
  have hE := hF'.2.1
  have hsel := hF'.2.2.2.2
  have hw' := hw
  obtain ⟨c, hc, -⟩ := hw'
  have hlet := Record.nodeLetters_dLinkPort (ext := ext) (Δr := Δr) (T := T) HD hnc hrot hS hi hc hl
  obtain ⟨ht, -, hent⟩ := hl
  rw [hparts] at ht
  simp only [localParts, Option.some.injEq] at ht
  subst ht
  obtain ⟨⟨pos, w, q, oT', kk⟩, he0, hpe, -, hk0⟩ :=
    hent (partL [] o (.loc (leafCount (𝐱 i)))) (by rw [hE]; simp)
  simp only [partL, List.append_nil, Prod.mk.injEq] at hpe hk0
  obtain ⟨hoo, rfl⟩ := hk0
  rw [hoo] at he0
  have hfx : flatten Cat r.program (Term.atom (localPiece (𝐱 i) U' V')) = 𝐱 i := rfl
  rw [hfx] at hD hlet ⊢
  have hseg := Record.fixed_seg (yT := yT) (yD := yD) code hw he hfe hext hap hact hone hσ hdR HD hnc hrot hS
    hkeyed hs he0 rfl hT.posAt (iD := iD) (vbD := vbD) (by simpa [hpe] using hD.posAt)
  subst hlT
  exact ⟨NodeSim.loc_letterMapD' hext hap he0 (by rw [hpe]) hT.posAt hD hseg hsel, hlet.1, hlet.2.1⟩


/-- **The step of a fixed node at its disc**: after the cups placed later the disc is its local tensor followed by its
legs with cups placed in them, with cups around (`DiscInsAt.local_wrapDec`); the local tensor against itself through
its root entry, at the only place of the local tensor in the disc, and the letters of its target carried by the legs
to the target of the disc (`NodeSimS.absorbD`, `EndWrap.nodeSimS_at`). -/
theorem Record.nodeInvDisc_fixed {i o t : ℕ} {s g : List ℕ} {e : ENode}
    (hw : WrapNodeAt Cat K r i o) (he : r.exprs[i]? = some e) (hfe : e = .fixed t s g ∨ e = .fixedMap t s g)
    (hext : ∀ b oT tag args x y, extMap b oT tag args x = some y → extCov oT tag args x)
    (hap : 𝐄.Pairwise (CoverApart extCov)) (hact : ∀ t, act t 1 = 1) (hone : ∀ a, act 1 a = a)
    (hσ : ∀ a : Letter, T.σ (P.X.letterOf (dualLetter a)) = (T.σ (P.X.letterOf a))⁻¹)
    (hvR : Δr.Valid 𝐊) (hdR : PartsDen Cat r.program (Δr.term 𝐊))
    (HD : ValueHyps Cat dimE K wk m₀ 𝐋 r) (hnc : NoColourLegs Cat K r) (hrot : RotLaws Cat dimE K)
    (hS : SeamWiresExist Cat r.program cands)
    (hkeyed : ∀ vT vD : ℕ, (𝐤𝐓)[vT]? = kD[vD]? → ((𝐤𝐓)[vT]?).isSome → yT[vT]? = yD[vD]?)
    (hs : Record.SeatK Cat K r cands ext Δr kD rotD i o) :
    Record.NodeInvDisc Cat K r 𝐋 cands ext extMap T code act 𝐈 𝐎 P.X passes U yT yD Δr i o := by
  classical
  intro iT vbT lT hT Pth F σ E' hl iD vbD lD hD hlT
  subst hlT
  have hi : i < r.exprs.length := (List.getElem?_eq_some_iff.mp he).1
  have hF := Record.fixed_facts (cands := cands) (ext := ext) (rotD := rotD) hw he hfe
  obtain ⟨U', V', hF'⟩ := hF
  have hparts := hF'.1
  have hE := hF'.2.1
  have hsel := hF'.2.2.2.2
  have hw' := hw
  obtain ⟨c, hc, -⟩ := hw'
  have hlet := Record.nodeLetters_dLinkDisc (code := code) (T := T) (hact := hact) (hone := hone) (hσ := hσ)
    HD hnc hrot hS hdR hi hc hl
  obtain ⟨hin, hout, Δ', hΔ', hinsAt, -, hlenT⟩ := hlet
  obtain ⟨Δ, hΔ, hfam, hh, hroot⟩ := hl
  rw [hparts] at hΔ hΔ'
  simp only [localParts, Option.some.injEq] at hΔ hΔ'
  subst hΔ hΔ'
  have hvF : F.Valid 𝐊 := FamDiscAt.valid hfam hvR
  have hdF : PartsDen Cat r.program (F.term 𝐊) := FamDiscAt.partsDen hfam hdR
  obtain ⟨G, Wp, sW, σG, hwr, ⟨B, rfl, hBins⟩, hagW, -⟩ := DiscInsAt.local_wrapDec hinsAt
  -- the local tensor stands at one path of the disc
  have hGsub : (F.term 𝐊).sub Wp = some ((Disc.local U' (some (.atom (localPiece (𝐱 i) U' V'))) B).term 𝐊) :=
    FamDiscAt.sub hwr.fam
  have hat1 : (F.term 𝐊).sub (Wp ++ [Step.compL]) = some (.atom (localPiece (𝐱 i) U' V')) := by
    rw [Term.sub_append _ _ _ _ hGsub]; simp [Disc.term, Term.sub]
  rw [hE] at hh
  obtain ⟨e', he', hk', ha'⟩ := discInsE_loc_atom Cat r hh (List.mem_singleton_self _) rfl
    (a := localPiece (𝐱 i) U' V') (by simp [partL, Disc.term, Term.sub])
  have hnot : ∀ Y, localPiece (𝐱 i) U' V' ≠ (𝐊).cup Y := by
    intro Y h
    have := congrArg Section14Composite.Piece.kind h
    simp [localPiece, plusKinds] at this
  have hcount : (F.term 𝐊).parts.count (localPiece (𝐱 i) U' V') ≤ 1 := by
    rw [DiscInsAt.count_parts hinsAt hnot]
    simp [Disc.term, Body.term, Term.parts]
  have hpath : e'.1 ++ e'.2.2.1 = Wp ++ [Step.compL] := Term.eq_of_sub_atom _ _ _ _ ha' hat1 hcount
  obtain ⟨e0, he0, hp0, -, hk0⟩ := hroot e' he'
  have hk0' : e0.2.2.2 = (o, .loc (leafCount (𝐱 i))) := by rw [hk0, hk']; rfl
  -- the place of the inner disc
  have hsubF := famDiscAt_compressedSub (Cat := Cat) (r := r) hfam
  have hbaseG : compressedBase (𝐜𝐃) (Pth ++ Wp) 0 =
      compressedBase (flatten Cat r.program (F.term 𝐊)) Wp (compressedBase (𝐜𝐃) Pth 0) :=
    compressedBase_append_of _ _ _ _ _ hsubF
  obtain ⟨iG, hG⟩ := EndWrap.posAtL_at code hact hone hσ hwr hdF _ _ _ _ hD
  rw [← hbaseG] at hG
  have hGt : flatten Cat r.program ((Disc.local U' (some (.atom (localPiece (𝐱 i) U' V'))) B).term 𝐊) =
      .comp (𝐱 i) (flatten Cat r.program (B.term 𝐊)) := rfl
  replace hG : PosAtL (outPC T P.X (𝐖)) 1 (𝐜𝐃) (.comp (𝐱 i) (flatten Cat r.program (B.term 𝐊)))
      (compressedBase (𝐜𝐃) (Pth ++ Wp) 0) iG vbD lT := hG
  have hsubG : compressedSub (𝐜𝐃) (Pth ++ Wp) = some (.comp (𝐱 i) (flatten Cat r.program (B.term 𝐊))) := by
    rw [compressedSub_append_bind, hsubF, ← hGt]; exact EndWrap.sub hwr
  have hb0 : compressedBase (𝐜𝐃) (e0.1 ++ e0.2.2.1) 0 = compressedBase (𝐜𝐃) (Pth ++ Wp) 0 := by
    rw [hp0, hpath, ← List.append_assoc, compressedBase_append_of _ _ _ _ _ hsubG]
    simp [compressedBase]
  -- the local tensor against itself
  have hGL := hG.compL
  have he0' : (e0.1, e0.2.1, e0.2.2.1, o, LetterPart.loc (leafCount (𝐱 i))) ∈ 𝐄 := by
    rw [← hk0']; exact he0
  have hseg := Record.fixed_seg (yT := yT) (yD := yD) code hw he hfe hext hap hact hone hσ hdR HD hnc hrot hS
    hkeyed hs he0 hk0' hT.posAt (by rw [hb0]; exact hGL.posAt)
  have hA := NodeSim.loc_letterMapD' (T := T) (code := code) (act := act) (inProgram := 𝐈) (X := P.X) (passes := passes)
    (U := U) hext hap he0' hb0 hT.posAt hGL hseg hsel
  -- the legs with the cups placed in them
  have hvG := FamDiscAt.valid hwr.fam hvF
  have hdG := FamDiscAt.partsDen hwr.fam hdF
  have hvB : B.Valid 𝐊 := hvG.1
  have hdB : PartsDen Cat r.program (B.term 𝐊) := (partsDen_comp_iff.mp (by simpa [Disc.term] using hdG)).2
  have hfreeB : OccFree (flatten Cat r.program (B.term 𝐊)) = true :=
    occFree_flatten_of_cups _ (BodyInsAt.parts_cups hBins (by simp [Body.term, Term.parts]))
  have hlenV : ∀ o', (runTgt (𝐖) (𝐱 i) o').length = V'.length := fun o' => by
    simpa [Disc.front, Body.front] using hlenT o'
  have hthr : ∀ k < (runTgt (𝐖) (𝐱 i) o).length, ∃ z,
      ((runSrc (𝐖) (flatten Cat r.program (B.term 𝐊))
        (compressedBase (𝐜𝐃) (Pth ++ Wp) 0 + leafCount (𝐱 i)))[k]?).map Prod.fst = some z ∧
      ((runTgt (𝐖) (flatten Cat r.program (B.term 𝐊))
        (compressedBase (𝐜𝐃) (Pth ++ Wp) 0 + leafCount (𝐱 i)))[σG k]?).map Prod.fst = some z := by
    intro k hk
    rw [hlenV] at hk
    obtain ⟨P', j', hs'⟩ := IdSurfB.bodyInsAt hBins (IdSurfB.leg (K := 𝐊) (w := V') Body.nil hk)
    have hBn : B.append .nil = B := Body.append_nil' B
    obtain ⟨h1, h2⟩ := IdSurfB.letters hs' .nil (compressedBase (𝐜𝐃) (Pth ++ Wp) 0 + leafCount (𝐱 i))
      (by rw [hBn]; exact hvB) (by rw [hBn]; exact hdB)
    exact ⟨_, by rw [h2]; rfl, by rw [h1]; rfl⟩
  obtain ⟨hlI, hlO⟩ := EndWrap.letters_at code hact hone hσ hwr hdF
  have houtB : 𝐎 (𝐱 i) = 𝐎 (flatten Cat r.program (B.term 𝐊)) := by
    rw [hout, hlO]; rfl
  have hwb : WireBands T code act 𝐈 𝐎 P.X (𝐖) passes 1 (𝐜𝐃) yD lT
      (.comp (𝐱 i) (flatten Cat r.program (B.term 𝐊))) (compressedBase (𝐜𝐃) (Pth ++ Wp) 0) vbD := hG.wireBands
  have hcomp := NodeSimS.absorbD (σ := σG) hA hwb hact hone hfreeB houtB hthr
  have hwrap := EndWrap.nodeSimS_at hact hone hσ hwr hvF hdF (compressedBase (𝐜𝐃) Pth 0)
    (by rw [← hbaseG]; exact hcomp)
  refine ⟨hwrap.congr_σ_lt fun k hk => ?_, hin, hout⟩
  rw [hlenV] at hk
  simp only [Body.front, List.append_nil] at hagW
  exact (hagW k hk).symm


/-- **The step of a fixed node** (`.fixed t s g` or `.fixedMap t s g`) at its three parts: its disc, its construction
(the disc alone) and the local tensor in its port. -/
theorem Record.nodeInv_fixed {i o t : ℕ} {s g : List ℕ} {e : ENode}
    (hw : WrapNodeAt Cat K r i o) (he : r.exprs[i]? = some e) (hfe : e = .fixed t s g ∨ e = .fixedMap t s g)
    (hext : ∀ b oT tag args x y, extMap b oT tag args x = some y → extCov oT tag args x)
    (hap : 𝐄.Pairwise (CoverApart extCov)) (hact : ∀ t, act t 1 = 1) (hone : ∀ a, act 1 a = a)
    (hσ : ∀ a : Letter, T.σ (P.X.letterOf (dualLetter a)) = (T.σ (P.X.letterOf a))⁻¹)
    (hvR : Δr.Valid 𝐊) (hdR : PartsDen Cat r.program (Δr.term 𝐊))
    (HD : ValueHyps Cat dimE K wk m₀ 𝐋 r) (hnc : NoColourLegs Cat K r) (hrot : RotLaws Cat dimE K)
    (hS : SeamWiresExist Cat r.program cands)
    (hkeyed : ∀ vT vD : ℕ, (𝐤𝐓)[vT]? = kD[vD]? → ((𝐤𝐓)[vT]?).isSome → yT[vT]? = yD[vD]?)
    (hs : Record.SeatK Cat K r cands ext Δr kD rotD i o) :
    Record.NodeInv Cat K r 𝐋 cands ext extMap T code act 𝐈 𝐎 P.X passes U yT yD Δr i o := by
  have hdisc : Record.NodeInvDisc Cat K r 𝐋 cands ext extMap T code act 𝐈 𝐎 P.X passes U yT yD Δr i o :=
    Record.nodeInvDisc_fixed hw he hfe hext hap hact hone hσ hvR hdR HD hnc hrot hS hkeyed hs
  have hF := Record.fixed_facts (cands := cands) (ext := ext) (rotD := rotD) hw he hfe
  obtain ⟨U', V', hF'⟩ := hF
  have hparts := hF'.1
  have hE := hF'.2.1
  refine ⟨hdisc, Record.nodeInvBody_of_disc hact (blank_emptyId Cat r.program T) ?_ hdisc,
    Record.nodeInvPort_fixed hw he hfe hext hap hact hone hσ hdR HD hnc hrot hS hkeyed hs⟩
  refine Record.hconv_of_bodyJ (fun bd hbd => ?_) ?_
  · rw [hparts] at hbd ⊢
    simp only [localParts, Option.some.injEq] at hbd
    subst hbd
    exact ⟨_, rfl, rfl⟩
  · rw [hE]
    exact .cons ⟨by simp [partL, prefL], rfl, rfl⟩ .nil

/-- **The step of a fixed tensor** `.fixed t s g`, in the form of the seated matching of the root (seats
`Record.SeatK`), related variables having one value (`hkeyed`). -/
theorem Record.seatStep_fixed
    (hext : ∀ b oT tag args x y, extMap b oT tag args x = some y → extCov oT tag args x)
    (hap : 𝐄.Pairwise (CoverApart extCov)) (hact : ∀ t, act t 1 = 1) (hone : ∀ a, act 1 a = a)
    (hσ : ∀ a : Letter, T.σ (P.X.letterOf (dualLetter a)) = (T.σ (P.X.letterOf a))⁻¹)
    (hvR : Δr.Valid 𝐊) (hdR : PartsDen Cat r.program (Δr.term 𝐊))
    (HD : ValueHyps Cat dimE K wk m₀ 𝐋 r) (hnc : NoColourLegs Cat K r) (hrot : RotLaws Cat dimE K)
    (hS : SeamWiresExist Cat r.program cands)
    (hkeyed : ∀ vT vD : ℕ, (𝐤𝐓)[vT]? = kD[vD]? → ((𝐤𝐓)[vT]?).isSome → yT[vT]? = yD[vD]?) :
    ∀ i o t s g, WrapNodeAt Cat K r i o → r.exprs[i]? = some (.fixed t s g) →
      (∀ a, a < i → ∀ o', WrapNodeAt Cat K r a o' → Record.SeatK Cat K r cands ext Δr kD rotD a o' →
        Record.NodeInv Cat K r 𝐋 cands ext extMap T code act 𝐈 𝐎 P.X passes U yT yD Δr a o') →
      Record.SeatK Cat K r cands ext Δr kD rotD i o →
      Record.NodeInv Cat K r 𝐋 cands ext extMap T code act 𝐈 𝐎 P.X passes U yT yD Δr i o :=
  fun _ _ _ _ _ hw he _ hs =>
    Record.nodeInv_fixed hw he (Or.inl rfl) hext hap hact hone hσ hvR hdR HD hnc hrot hS hkeyed hs

/-- **The step of a fixed map** `.fixedMap t s g`, in the form of the seated matching of the root (seats
`Record.SeatK`), related variables having one value (`hkeyed`). -/
theorem Record.seatStep_fixedMap
    (hext : ∀ b oT tag args x y, extMap b oT tag args x = some y → extCov oT tag args x)
    (hap : 𝐄.Pairwise (CoverApart extCov)) (hact : ∀ t, act t 1 = 1) (hone : ∀ a, act 1 a = a)
    (hσ : ∀ a : Letter, T.σ (P.X.letterOf (dualLetter a)) = (T.σ (P.X.letterOf a))⁻¹)
    (hvR : Δr.Valid 𝐊) (hdR : PartsDen Cat r.program (Δr.term 𝐊))
    (HD : ValueHyps Cat dimE K wk m₀ 𝐋 r) (hnc : NoColourLegs Cat K r) (hrot : RotLaws Cat dimE K)
    (hS : SeamWiresExist Cat r.program cands)
    (hkeyed : ∀ vT vD : ℕ, (𝐤𝐓)[vT]? = kD[vD]? → ((𝐤𝐓)[vT]?).isSome → yT[vT]? = yD[vD]?) :
    ∀ i o t s g, WrapNodeAt Cat K r i o → r.exprs[i]? = some (.fixedMap t s g) →
      (∀ a, a < i → ∀ o', WrapNodeAt Cat K r a o' → Record.SeatK Cat K r cands ext Δr kD rotD a o' →
        Record.NodeInv Cat K r 𝐋 cands ext extMap T code act 𝐈 𝐎 P.X passes U yT yD Δr a o') →
      Record.SeatK Cat K r cands ext Δr kD rotD i o →
      Record.NodeInv Cat K r 𝐋 cands ext extMap T code act 𝐈 𝐎 P.X passes U yT yD Δr i o :=
  fun _ _ _ _ _ hw he _ hs =>
    Record.nodeInv_fixed hw he (Or.inr rfl) hext hap hact hone hσ hvR hdR HD hnc hrot hS hkeyed hs

end SymPlGH.Paper.Section14Record
