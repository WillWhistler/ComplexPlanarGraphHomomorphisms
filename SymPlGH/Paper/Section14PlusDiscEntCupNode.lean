module

public import SymPlGH.Paper.Section14PlusDiscEntFixedAt
public import SymPlGH.Paper.Section14PlusDiscFamilyEntCupSlot
public import SymPlGH.Paper.Section14PlusDiscLeafCup
public import SymPlGH.Paper.Section14PlusRootSimFacts

/-!
# The typed letters of the images at the cup of a node (Section 14.10, Lemma 14.47)

The cup of a string `X` stands in `D⁺` as one leaf, and in the written-out disc of the root as the cups of the single
letters of `X`, nested (`Cat.cupPorts`), at the place of its root entry; the letter map takes the letter `k` of the cup to
the cup of the letter `k`. At the same right lift the typed letter of the cup of `D⁺` at `k` (or at its dual place) and
the typed letter of the nested cup of the letter `k` have one sort (`cupPorts_entry`, `cupSlot_entry`;
`Record.entSim_cupLeaf`). The cup of the disc of the node is an atom, so it keeps its right lift through the cups placed
later (`discInsE_lift`), and the step of a cup node follows (`Record.entInv_cup_at`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.Evaluation.Odd.Record SymPlGH.NativeOwner
open SymPlGH.Evaluation.Odd.Record.EvenProg (inPC outPC)
open SymPlGH.Paper.Section14Composite SymPlGH.Paper.Decorations

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit} {r : Record}
  {leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature} {cands : Bool → List Letter}
  {ext : ExtLetterEs} {extMap : ℕ → ℕ → ℕ → List ℕ → ℕ × ℕ → Option (ℕ × ℕ)}
  {RT : RecordDatum P.L} {H : Type} [Group H] {T : LiftedLetters RT P.R.letters H} {d : ℕ}
  {U : ℕ × ℕ → Prop} {Δr : Disc Letter (Section14Composite.Piece P)} {extCov : ℕ → ℕ → List ℕ → ℕ × ℕ → Prop}

set_option quotPrecheck false
set_option hygiene false

local notation "𝐖" => Cat.plusProgram r.program
local notation "𝐊" => plusKinds Cat r.program
local notation "𝐜𝐃" => flatten Cat r.program (Δr.term (𝐊))
local notation "𝐄" => (Record.letterEs' Cat K r leg cands ext r.rootNode 0).1
local notation "𝐌" => Record.letterMapD' Cat K r leg cands ext extMap 𝐜𝐃
local notation "𝐈" => inPC T P.X (𝐖)
local notation "𝐎" => outPC T P.X (𝐖)
local notation "𝐄𝐒" => Record.EntSim Cat K r leg cands ext extMap T 𝐈 𝐎 P.X U Δr

variable (hσ : ∀ y : Letter, T.σ (P.X.letterOf (dualLetter y)) = (T.σ (P.X.letterOf y))⁻¹)
  (hdualL : ∀ (m : H) (y : Letter),
    T.lo (T.σ (P.X.letterOf y) * m) (P.X.letterOf (dualLetter y)) = RT.dual (T.lo m (P.X.letterOf y)))
  (hds : ∀ b, RT.letterSort (RT.dual b) = RT.letterSort b)
include hσ hdualL hds

/-- **The cup of a string in `D⁺` and the nested cups of its letters in the disc of the root at the same right lift**,
the letter map taking the letter `k` of the cup to the cup of the letter `k`. -/
theorem Record.entSim_cupLeaf {p0 : ℕ × Bool} {X : Word} (hX : Cat.Listed X) (hw : portWordAt (𝐖) p0 = X)
    {o oD iD vbD : ℕ} {l : H}
    (hD : PosAtL 𝐎 1 (𝐜𝐃) (Cat.cupPorts r.program (Section14Composite.leafPorts Cat r.program X)) oD iD vbD l)
    (hmap : ∀ k, U (o, k) → k < X.length → 𝐌 (o, k) = (oD + 2 * k, 0)) :
    𝐄𝐒 (.cup p0) o l := by
  intro x a hx ha
  obtain ⟨j, b, hidx, hb, hs⟩ := cupPorts_entry Cat r.program hσ hdualL hds (ps := [p0]) ha
  simp only [cupGroupLens, List.map_cons, List.map_nil, cupGroupIndex] at hidx
  split_ifs at hidx with hc
  cases hidx
  obtain ⟨hxo, hxl⟩ := hc
  rw [hw] at hxl
  have hb' : (T.word (X.map P.X.letterOf) l)[x.2]? = some b := by
    simpa [PlusCatalogue.pws, hw] using hb
  refine ⟨b, ?_, hs⟩
  have hx' : x = (o, x.2) := Prod.ext hxo rfl
  rw [hx'] at hx ⊢
  rw [hmap x.2 hx hxl]
  exact cupSlot_entry hσ hX hD hb'

/-- **The step of a cup node at the disc of the root**: its parts the bend of the string `X`, the construction of that
bend alone and the cup of `X` in its port; its expansion the cup of a port with the string `X`; its letter entries the
cup in its three parts. -/
theorem Record.entInv_cupShape_at {i o : ℕ} {X : Word} {p0 : ℕ × Bool} (code : RT.Perms ↪ Fin d)
    {act : H → RT.Perms → RT.Perms} (hact : ∀ t, act t 1 = 1) (hone : ∀ a, act 1 a = a)
    (hdR : PartsDen Cat r.program (Δr.term 𝐊))
    (hext : ∀ base o tag args x y, extMap base o tag args x = some y → extCov o tag args x)
    (hap : 𝐄.Pairwise (CoverApart extCov)) (hX : Cat.Listed X) (hw : portWordAt (𝐖) p0 = X)
    (hx : Record.xAt Cat K r i = .cup p0)
    (hparts : Record.partsAt' Cat leg cands K r i =
      ⟨some (.bend X), some (.disc (.bend X) .nil), some (.atom ((𝐊).cup X))⟩)
    (hE : Record.letterEs' Cat K r leg cands ext i o =
      ([partL [] o (.cup X.length 0)], [partL [Step.tens_l] o (.cup X.length 0)], [partL [] o (.cup X.length 0)])) :
    Record.EntInv Cat K r leg cands ext extMap T 𝐈 𝐎 P.X U Δr i o := by
  have hid : 𝐎 (flatten Cat r.program (.ident [])) = 1 := (ins_id_empty Cat r.program T).2
  have hcup : ∀ Y, 𝐎 (flatten Cat r.program (.atom ((𝐊).cup Y))) = 1 := fun Y => (ins_cup_plain Cat r.program T hσ Y).2.1
  have hmul : ∀ f g, 𝐎 (flatten Cat r.program (.tensor f g)) = 𝐎 (flatten Cat r.program g) * 𝐎 (flatten Cat r.program f) :=
    fun f g => outPC_tensor _ _
  have hins : ∀ (b : Body Letter (Section14Composite.Piece P)) n Y, Cat.Listed (Y ++ WordNode.dualWord Y) →
      (∀ c ∈ (b.term 𝐊).parts, c.kind = .bend → Cat.Listed c.tgt) →
      𝐎 (flatten Cat r.program ((b.insertCup 𝐊 n Y).term 𝐊)) = 𝐎 (flatten Cat r.program (b.term 𝐊)) := by
    intro b n Y hY hb
    have hY' : Cat.Listed Y := fun a ha => hY a (List.mem_append_left _ ha)
    exact (InsAgree.bodyInsert (code := code) Cat r.program hact hone hσ hY' b n hb).output.symm
  have hidIns : ∀ (L : Word) n Y, Cat.Listed (Y ++ WordNode.dualWord Y) →
      𝐎 (flatten Cat r.program (.ident (L.take n ++ (Y ++ dualStr 𝐊 Y) ++ L.drop n))) =
        𝐎 (flatten Cat r.program (.ident L)) :=
    fun L n Y hY => out_id_insert Cat r.program T hσ L Y n hY
  have hprev : ∀ Y, (fun c : Section14Composite.Piece P => c.kind = .bend → Cat.Listed c.tgt) ((𝐊).cup Y) →
      Cat.Listed (Y ++ WordNode.dualWord Y) := fun Y h => h rfl
  have hokF : ∀ Pth F, FamDiscAt Δr Pth F → ∀ c ∈ (F.term 𝐊).parts, c.kind = .bend → Cat.Listed c.tgt :=
    fun Pth F hfam c hc _ => ((FamDiscAt.partsDen hfam hdR).1 c hc).2.2
  have hmapOf : ∀ {e0 : LetterEntry}, e0 ∈ 𝐄 → e0.2.2.2 = (o, .cup X.length 0) →
      ∀ k, U (o, k) → k < X.length → 𝐌 (o, k) = (compressedBase (𝐜𝐃) (e0.1 ++ e0.2.2.1) 0 + 2 * k, 0) := by
    intro e0 he0 hk k _ hkl
    obtain ⟨p0', w0, q0, o0, k0⟩ := e0
    simp only [Prod.mk.injEq] at hk
    obtain ⟨h1, h2⟩ := hk
    subst o0 k0
    have := letterMapD'_cup_apart (extMap := extMap) (cD := 𝐜𝐃) hext hap he0 rfl (Nat.zero_le k) (by omega)
    simpa using this
  refine ⟨?_, ?_, ?_⟩
  · intro iT vbT lT hT Pth F σ E' hl iD vbD lD hD hlt
    obtain ⟨Δ, hΔ, hfam, hh, hroot⟩ := hl
    rw [hparts] at hΔ
    simp only [Option.some.injEq] at hΔ
    subst hΔ
    rw [hE] at hh
    obtain ⟨e', he', hk', ha', hlift⟩ := discInsE_lift (out := fun s => 𝐎 (flatten Cat r.program s)) hid hcup hmul
      hins hidIns hprev hh (List.mem_singleton_self _) rfl (fun _ => rfl)
      (a := (𝐊).cup X) (by simp [partL, Disc.term, Term.sub]) (hokF _ _ hfam)
    obtain ⟨e0, he0, hp0, -, hk0⟩ := hroot e' he'
    have hc' : compressedSub (𝐜𝐃) Pth = some (flatten Cat r.program (F.term (𝐊))) :=
      compressedSub_flatten (FamDiscAt.sub hfam)
    obtain ⟨i', vb', hxD⟩ := posAtL_flatten_sub _ _ _ _ _ _ _ hD ha'
    rw [hlift lD] at hxD
    have hl0 : tLift (fun s => 𝐎 (flatten Cat r.program s)) ((Disc.bend X).term 𝐊)
        ((partL [] o (.cup X.length 0)).1 ++ (partL [] o (.cup X.length 0)).2.2.1) lD = lD := by
      simp [partL, Disc.term, tLift]
    rw [hl0] at hxD
    have hbase : compressedBase (𝐜𝐃) (e0.1 ++ e0.2.2.1) 0 =
        compressedBase (flatten Cat r.program (F.term (𝐊))) (e'.1 ++ e'.2.2.1) (compressedBase (𝐜𝐃) Pth 0) := by
      rw [hp0]; exact compressedBase_append_of _ _ _ _ _ hc'
    rw [← hbase] at hxD
    rw [hlt, hx]
    exact Record.entSim_cupLeaf hσ hdualL hds hX hw hxD (hmapOf he0 (by rw [hk0, hk']; rfl))
  · intro iT vbT lT hT Pth Bi Bp σ E' hl iD vbD lD hD hlt
    have hc' := Record.dLinkBody_sub hl
    obtain ⟨b, hb, ⟨Pd, q, lam, Bpre, hfamB, -⟩, hh, hroot⟩ := hl
    rw [hparts] at hb
    simp only [Option.some.injEq] at hb
    subst hb
    rw [hE] at hh
    have hokB : ∀ c ∈ (Bi.term 𝐊).parts, c.kind = .bend → Cat.Listed c.tgt := by
      intro c hc
      apply hokF _ _ hfamB c
      cases lam <;> simp [Disc.term, Term.parts, parts_body_append, hc]
    obtain ⟨e', he', hk', ha', hlift⟩ := bodyInsE_lift (out := fun s => 𝐎 (flatten Cat r.program s)) hid hcup hmul
      hins hidIns hprev hh (List.mem_singleton_self _) rfl (fun _ => rfl)
      (a := (𝐊).cup X) (by simp [partL, Body.term, Disc.term, Term.sub]) hokB
    obtain ⟨e0, he0, hp0, -, hk0⟩ := hroot e' he'
    have ha2 := append_sub_left Bi Bp _ _ ha'
    obtain ⟨i', vb', hxD⟩ := posAtL_flatten_sub _ _ _ _ _ _ _ hD ha2
    rw [tLift_append hid hmul Bi Bp _ _ _ ha', hlift] at hxD
    have hl0 : ∀ l, tLift (fun s => 𝐎 (flatten Cat r.program s)) ((Body.disc (Disc.bend X) .nil).term 𝐊)
        ((partL [Step.tens_l] o (.cup X.length 0)).1 ++ (partL [Step.tens_l] o (.cup X.length 0)).2.2.1) l = l := by
      intro l; simp [partL, Body.term, Disc.term, tLift, hid, permLift]
    rw [hl0] at hxD
    have hbase : compressedBase (𝐜𝐃) (e0.1 ++ e0.2.2.1) 0 =
        compressedBase (flatten Cat r.program ((Bi.append Bp).term (𝐊))) (e'.1 ++ e'.2.2.1)
          (compressedBase (𝐜𝐃) Pth 0) := by
      rw [hp0]; exact compressedBase_append_of _ _ _ _ _ hc'
    rw [← hbase] at hxD
    rw [hlt, hx]
    exact Record.entSim_cupLeaf hσ hdualL hds hX hw hxD (hmapOf he0 (by rw [hk0, hk']; rfl))
  · intro iT vbT lT hT Pth t hl iD vbD lD hD hlt
    obtain ⟨ht, hkept, hroot⟩ := hl
    rw [hparts] at ht
    simp only [Option.some.injEq] at ht
    subst ht
    rw [hE] at hroot
    obtain ⟨e0, he0, hp0, -, hk0⟩ := hroot _ (List.mem_singleton_self _)
    have hbase : compressedBase (𝐜𝐃) (e0.1 ++ e0.2.2.1) 0 = compressedBase (𝐜𝐃) Pth 0 := by
      rw [hp0]; simp [partL]
    rw [← hbase] at hD
    rw [hlt, hx]
    exact Record.entSim_cupLeaf hσ hdualL hds hX hw hD (hmapOf he0 (by rw [hk0]; rfl))

omit hdualL hds in
theorem Record.cupWord_listed {p : ℕ} (hW : Cat.WordsListed r.program) (hp : p < r.program.length) :
    portWordAt (𝐖) (Cat.flatAddr r.program p, false) = Cat.flatW (r.program.word p) ∧
      Cat.Listed (Cat.flatW (r.program.word p)) := by
  have hw := portWordAt_flatAddr_false Cat r.program hp
  refine ⟨hw, ?_⟩
  have := PlusCatalogue.portWordAt_listed hW (Cat.flatAddr r.program p, false)
  rw [hw] at this
  exact this

/-- **The step of a cup node standing in `D⁺`, at the disc of the root**, its port a word of the program. -/
theorem Record.entInv_cup_at {i o p : ℕ} (code : RT.Perms ↪ Fin d)
    {act : H → RT.Perms → RT.Perms} (hact : ∀ t, act t 1 = 1) (hone : ∀ a, act 1 a = a)
    (hdR : PartsDen Cat r.program (Δr.term 𝐊))
    (hext : ∀ base o tag args x y, extMap base o tag args x = some y → extCov o tag args x)
    (hap : 𝐄.Pairwise (CoverApart extCov)) (hW : Cat.WordsListed r.program)
    (he : r.exprs[i]? = some (.cup p)) (hw : WrapNodeAt Cat K r i o) (hp : p < r.program.length) :
    Record.EntInv Cat K r leg cands ext extMap T 𝐈 𝐎 P.X U Δr i o := by
  obtain ⟨hwd, hX⟩ := Record.cupWord_listed hσ hW hp
  exact Record.entInv_cupShape_at hσ hdualL hds code hact hone hdR hext hap hX hwd (Record.xAt_cup hw he)
    (Record.partsAt'_cup he) (Record.letterEs'_cup he)

end SymPlGH.Paper.Section14Record
