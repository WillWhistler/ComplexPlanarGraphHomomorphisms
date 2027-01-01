module

public import SymPlGH.Paper.Section14PlusDiscNodeStepBody
public import SymPlGH.Paper.Section14PlusDiscNodeStepAbsorb
public import SymPlGH.Paper.Section14PlusDiscFamilyGroupTreeAt

/-!
# The steps of an application and of a composite of maps (Section 14.10, Lemma 14.47)

An application `m a` has the parts of the composite of the local tensor of `a` in its port with the construction (C1)
of `m` (`compParts`): a disc alone, or no parts. Its invariant follows from those of `a` (at its port) and `m` (at its
construction), both earlier nodes standing in `D⁺` (`Record.nodeInv_apply`).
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
  {code : RT.Perms ↪ Fin d} {act : H → RT.Perms → RT.Perms}
  {X : CompressedExpansion P.R.signature} {passes : ℕ → ℕ × Bool → ℕ × Bool → ℕ → Prop} {U : ℕ × ℕ → Prop}
  {yT yD : List (Fin d)} {Δr : Disc Letter (Section14Composite.Piece P)}

set_option quotPrecheck false
set_option hygiene false

local notation "𝐖" => Cat.plusProgram r.program
local notation "𝐊" => plusKinds Cat r.program
local notation "𝐅" => fun (t : Disc Letter (Section14Composite.Piece P)) => flatten Cat r.program (t.term 𝐊)
local notation "𝐈" => inPC T X (𝐖)
local notation "𝐎" => outPC T X (𝐖)
local notation "𝐈𝐧𝐯" => Record.NodeInv Cat K r leg cands ext extMap T code act 𝐈 𝐎 X passes U yT yD Δr

/-- **The parts of an application** are those of the composite of its argument with its map. -/
theorem Record.partsAt'_apply {i m a : ℕ} (he : r.exprs[i]? = some (.apply m a)) :
    Record.partsAt' Cat leg cands K r i =
      compParts Cat r.program (Record.envParts' Cat leg cands K r i a) (Record.envParts' Cat leg cands K r i m) := by
  obtain ⟨hi, he'⟩ := List.getElem?_eq_some_iff.mp he
  rw [partsAt'_eq_env Cat leg cands K r i hi, he',
    nodePartsWith_of_ne _ _ _ _ _ _ _ _ _ _ (by intro _ _ _ _ h; cases h)]
  rfl

/-- **The parts of a composite** are a disc alone, or none. -/
theorem compParts_cases (na nm : NodeParts P) :
    compParts Cat r.program na nm = ⟨none, none, none⟩ ∨
      ∃ l b, na.port = some l ∧ nm.body = some b ∧
        compParts Cat r.program na nm = discParts (.local (l.src 𝐊) (some l) b) := by
  unfold compParts
  rcases hl : na.port with _ | l <;> rcases hb : nm.body with _ | b
  · exact Or.inl rfl
  · exact Or.inl rfl
  · exact Or.inl rfl
  · simp only []
    split_ifs
    · exact Or.inr ⟨l, b, rfl, rfl, rfl⟩
    · exact Or.inl rfl

/-- **The step of an application**: from the invariants of the earlier nodes standing in `D⁺`, the places of the parts
in the disc of the application (`hdec`, `hconv`). -/
theorem Record.nodeInv_apply {i o m a : ℕ} (he : r.exprs[i]? = some (.apply m a)) (hw : WrapNodeAt Cat K r i o)
    (ih : ∀ a', a' < i → ∀ o', WrapNodeAt Cat K r a' o' → 𝐈𝐧𝐯 a' o')
    (hact : ∀ t, act t 1 = 1) (hone : ∀ a, act 1 a = a)
    (hcup : ∀ C, CupImg 𝐊 C → BendsListed Cat (C.term 𝐊) →
      Blank T X (𝐖) (𝐅 C) ∧ ∀ o', (runTgt (𝐖) (𝐅 C) o').length = (C.front 𝐊).length)
    (hbr : BendsListed Cat (Δr.term 𝐊))
    (he0 : Blank T X (𝐖) (flatten Cat r.program (.ident [])))
    (hdec : ∀ Pth F σ E', Record.DLinkDisc Cat K r leg cands ext Δr i o Pth F σ E' →
      ∃ (G : Disc Letter (Section14Composite.Piece P)) (Wp : List Step) (s σG : ℕ → ℕ)
        (l : Term Letter (Section14Composite.Piece P)) (B : Body Letter (Section14Composite.Piece P))
        (Eb : List LetterEntry),
        EndWrap 𝐊 G F Wp s ∧ G = .local (l.src 𝐊) (some l) B ∧
        (∀ k < (runTgt (𝐖) (Record.xAt Cat K r i) o).length, σ k = s (σG k)) ∧
        Record.DLinkPort Cat K r leg cands ext Δr a (Record.childOff Cat K r i [Step.compL] o)
          (Pth ++ Wp ++ [Step.compL]) l ∧
        Record.DLinkBody Cat K r leg cands ext Δr m (Record.childOff Cat K r i [Step.compR] o)
          (Pth ++ Wp ++ [Step.compR]) B .nil σG Eb)
    (hconv : ∀ Pth Bimg Bpost σ E', Record.DLinkBody Cat K r leg cands ext Δr i o Pth Bimg Bpost σ E' →
      ∃ (F : Disc Letter (Section14Composite.Piece P)) (E'' : List LetterEntry), Bimg = .disc F .nil ∧
        Record.DLinkDisc Cat K r leg cands ext Δr i o (Pth ++ [Step.tens_l]) F σ E'') :
    𝐈𝐧𝐯 i o := by
  obtain ⟨ha, hwa⟩ := Record.childAt Cat K r hw he WrapChild.applyL
  obtain ⟨hm, hwm⟩ := Record.childAt Cat K r hw he WrapChild.applyR
  have hP := Record.partsAt'_apply (Cat := Cat) (leg := leg) (cands := cands) (K := K) he
  rcases compParts_cases (Cat := Cat) (r := r) (Record.envParts' Cat leg cands K r i a)
    (Record.envParts' Cat leg cands K r i m) with h0 | ⟨l, b, -, -, hd⟩
  · exact Record.nodeInv_of_none (hP.trans h0)
  · refine Record.nodeInv_of_discParts (hP.trans hd) hact he0 hconv ?_
    exact Record.nodeInvDisc_comp (Record.xAt_apply hw he) hact hone hcup hbr he0 hdec
      (ih a ha _ hwa).2.2 (ih m hm _ hwm).2.1

end SymPlGH.Paper.Section14Record

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.Evaluation.Odd.Record SymPlGH.NativeOwner
open SymPlGH.Evaluation.Odd.Record.EvenProg (inPC outPC)
open SymPlGH.Paper.Section14Composite SymPlGH.Paper.Decorations

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit} {r : Record}
  {leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature} {cands : Bool → List Letter}
  {ext : ExtLetterEs} {extMap : ℕ → ℕ → ℕ → List ℕ → ℕ × ℕ → Option (ℕ × ℕ)}
  {RT : RecordDatum P.L} {H : Type} [Group H] {T : LiftedLetters RT P.R.letters H} {d : ℕ}
  {code : RT.Perms ↪ Fin d} {act : H → RT.Perms → RT.Perms}
  {X : CompressedExpansion P.R.signature} {passes : ℕ → ℕ × Bool → ℕ × Bool → ℕ → Prop} {U : ℕ × ℕ → Prop}
  {yT yD : List (Fin d)} {Δr : Disc Letter (Section14Composite.Piece P)}

set_option quotPrecheck false
set_option hygiene false

local notation "𝐖" => Cat.plusProgram r.program
local notation "𝐊" => plusKinds Cat r.program
local notation "𝐜𝐃" => flatten Cat r.program (Δr.term (𝐊))
local notation "𝐅" => fun (t : Disc Letter (Section14Composite.Piece P)) => flatten Cat r.program (t.term 𝐊)
local notation "𝐈" => inPC T X (𝐖)
local notation "𝐎" => outPC T X (𝐖)
local notation "𝐌" => Record.letterMapD' Cat K r leg cands ext extMap 𝐜𝐃
local notation "𝐰" => WireMove T code act 𝐈 𝐎 X (𝐖) passes 1 (𝐜𝐃) yD
local notation "𝐈𝐧𝐯" => Record.NodeInv Cat K r leg cands ext extMap T code act 𝐈 𝐎 X passes U yT yD Δr

/-- **The parts of a composite of maps**: the disc of its first node kept (the second a juxtaposition of identities, a
cup placeable at every gap), or the parts of the composite. -/
theorem Record.partsAt'_mcomp {i a b : ℕ} (he : r.exprs[i]? = some (.mcomp a b)) :
    (∃ Δ t, (Record.envParts' Cat leg cands K r i a).disc = some Δ ∧
      (Record.envParts' Cat leg cands K r i b).port = some t ∧ t.atoms = 0 ∧
      Record.partsAt' Cat leg cands K r i = discParts Δ) ∨
    Record.partsAt' Cat leg cands K r i =
      compParts Cat r.program (Record.envParts' Cat leg cands K r i a) (Record.envParts' Cat leg cands K r i b) := by
  obtain ⟨hi, he'⟩ := List.getElem?_eq_some_iff.mp he
  rw [partsAt'_eq_env Cat leg cands K r i hi, he',
    nodePartsWith_of_ne _ _ _ _ _ _ _ _ _ _ (by intro _ _ _ _ h; cases h)]
  simp only [nodeParts, regroupParts]
  rcases hA : (Record.envParts' Cat leg cands K r i a).disc with _ | Δ <;>
    rcases hB : (Record.envParts' Cat leg cands K r i b).port with _ | t <;>
    rcases hT : (r.exprLegs K b).map Prod.snd with _ | T
  all_goals first | exact Or.inr rfl | skip
  dsimp only
  split_ifs with hc
  · exact Or.inl ⟨Δ, t, rfl, rfl, hc.1, rfl⟩
  · exact Or.inr rfl

/-- **The step of a composite of maps**: kept as the disc of its first node (`hkeep`, the letters of the identities of
the second read at the target of the disc) or as a composite (`hdec`, as for an application). -/
theorem Record.nodeInv_mcomp {i o a b : ℕ} (he : r.exprs[i]? = some (.mcomp a b)) (hw : WrapNodeAt Cat K r i o)
    (ih : ∀ a', a' < i → ∀ o', WrapNodeAt Cat K r a' o' → 𝐈𝐧𝐯 a' o')
    (hact : ∀ t, act t 1 = 1) (hone : ∀ a, act 1 a = a)
    (hcup : ∀ C, CupImg 𝐊 C → BendsListed Cat (C.term 𝐊) →
      Blank T X (𝐖) (𝐅 C) ∧ ∀ o', (runTgt (𝐖) (𝐅 C) o').length = (C.front 𝐊).length)
    (hbr : BendsListed Cat (Δr.term 𝐊))
    (he0 : Blank T X (𝐖) (flatten Cat r.program (.ident [])))
    (hout : 𝐎 (Record.xAt Cat K r a) = 𝐎 (Record.xAt Cat K r b))
    (hkeep : ∀ Pth F σ E', Record.DLinkDisc Cat K r leg cands ext Δr i o Pth F σ E' →
      ∃ σa Ea, Record.DLinkDisc Cat K r leg cands ext Δr a o Pth F σa Ea ∧
        (∀ (k : ℕ) (x : (ℕ × ℕ) × Bool),
          (runSrc (𝐖) (Record.xAt Cat K r b) (o + leafCount (Record.xAt Cat K r a)))[k]? = some x →
          U x.1 → ∃ z, ((runTgt (𝐖) (𝐅 F) (compressedBase (𝐜𝐃) Pth 0))[σa k]?).map Prod.fst = some z ∧
            𝐰 z (𝐌 x.1) 1) ∧
        (∀ (k : ℕ) (x : (ℕ × ℕ) × Bool),
          (runTgt (𝐖) (Record.xAt Cat K r b) (o + leafCount (Record.xAt Cat K r a)))[k]? = some x →
          U x.1 → ∃ z, ((runTgt (𝐖) (𝐅 F) (compressedBase (𝐜𝐃) Pth 0))[σ k]?).map Prod.fst = some z ∧
            𝐰 (𝐌 x.1) z 1))
    (hdec : ∀ Pth F σ E', Record.DLinkDisc Cat K r leg cands ext Δr i o Pth F σ E' →
      ∃ (G : Disc Letter (Section14Composite.Piece P)) (Wp : List Step) (s σG : ℕ → ℕ)
        (l : Term Letter (Section14Composite.Piece P)) (B : Body Letter (Section14Composite.Piece P))
        (Eb : List LetterEntry),
        EndWrap 𝐊 G F Wp s ∧ G = .local (l.src 𝐊) (some l) B ∧
        (∀ k < (runTgt (𝐖) (Record.xAt Cat K r i) o).length, σ k = s (σG k)) ∧
        Record.DLinkPort Cat K r leg cands ext Δr a (Record.childOff Cat K r i [Step.compL] o)
          (Pth ++ Wp ++ [Step.compL]) l ∧
        Record.DLinkBody Cat K r leg cands ext Δr b (Record.childOff Cat K r i [Step.compR] o)
          (Pth ++ Wp ++ [Step.compR]) B .nil σG Eb)
    (hconv : ∀ Pth Bimg Bpost σ E', Record.DLinkBody Cat K r leg cands ext Δr i o Pth Bimg Bpost σ E' →
      ∃ (F : Disc Letter (Section14Composite.Piece P)) (E'' : List LetterEntry), Bimg = .disc F .nil ∧
        Record.DLinkDisc Cat K r leg cands ext Δr i o (Pth ++ [Step.tens_l]) F σ E'') :
    𝐈𝐧𝐯 i o := by
  obtain ⟨ha, hwa⟩ := Record.childAt Cat K r hw he WrapChild.mcompL
  obtain ⟨hb, hwb⟩ := Record.childAt Cat K r hw he WrapChild.mcompR
  have hxc := Record.xAt_mcomp hw he
  rcases Record.partsAt'_mcomp (Cat := Cat) (leg := leg) (cands := cands) (K := K) he with
    ⟨Δ, t, -, hB, hz, hP⟩ | hP
  · have hg : IsIdTree (Record.xAt Cat K r b) := envParts'_port_isIdTree Cat leg cands K r hB hz
    have hoL : Record.childOff Cat K r i [Step.compL] o = o := by
      simp [Record.childOff, hxc.2.2, compressedBase]
    refine Record.nodeInv_of_discParts hP hact he0 hconv ?_
    exact Record.nodeInvDisc_absorb ⟨hxc.1, hxc.2.2⟩ hact hone hout hg.occFree (hg.compPairs_nil _ _)
      (hg.leaves _) hkeep (hoL ▸ (ih a ha _ hwa).1)
  · rcases compParts_cases (Cat := Cat) (r := r) (Record.envParts' Cat leg cands K r i a)
      (Record.envParts' Cat leg cands K r i b) with h0 | ⟨l, bb, -, -, hd⟩
    · exact Record.nodeInv_of_none (hP.trans h0)
    · refine Record.nodeInv_of_discParts (hP.trans hd) hact he0 hconv ?_
      exact Record.nodeInvDisc_comp hxc hact hone hcup hbr he0 hdec (ih a ha _ hwa).2.2 (ih b hb _ hwb).2.1

end SymPlGH.Paper.Section14Record

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.Evaluation.Odd.Record SymPlGH.NativeOwner
open SymPlGH.Evaluation.Odd.Record.EvenProg (inPC outPC)
open SymPlGH.Paper.Section14Composite SymPlGH.Paper.Decorations

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit} {r : Record}
  {leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature} {cands : Bool → List Letter}
  {ext : ExtLetterEs} {extMap : ℕ → ℕ → ℕ → List ℕ → ℕ × ℕ → Option (ℕ × ℕ)}
  {RT : RecordDatum P.L} {H : Type} [Group H] {T : LiftedLetters RT P.R.letters H} {d : ℕ}
  {code : RT.Perms ↪ Fin d} {act : H → RT.Perms → RT.Perms}
  {X : CompressedExpansion P.R.signature} {passes : ℕ → ℕ × Bool → ℕ × Bool → ℕ → Prop} {U : ℕ × ℕ → Prop}
  {yT yD : List (Fin d)} {Δr : Disc Letter (Section14Composite.Piece P)}

set_option quotPrecheck false
set_option hygiene false

local notation "𝐖" => Cat.plusProgram r.program
local notation "𝐊" => plusKinds Cat r.program
local notation "𝐜𝐃" => flatten Cat r.program (Δr.term (𝐊))
local notation "𝐅" => fun (t : Disc Letter (Section14Composite.Piece P)) => flatten Cat r.program (t.term 𝐊)
local notation "𝐈" => inPC T X (𝐖)
local notation "𝐎" => outPC T X (𝐖)
local notation "𝐌" => Record.letterMapD' Cat K r leg cands ext extMap 𝐜𝐃
local notation "𝐰" => WireMove T code act 𝐈 𝐎 X (𝐖) passes 1 (𝐜𝐃) yD
local notation "𝐈𝐧𝐯" => Record.NodeInv Cat K r leg cands ext extMap T code act 𝐈 𝐎 X passes U yT yD Δr

/-- **The expansion of a cup placed in a front standing in `D⁺`**: the expansion of its node followed by the identities
beside the cup. -/
theorem Record.xAt_placeCup {i o p a n : ℕ} (hw : WrapNodeAt Cat K r i o) (he : r.exprs[i]? = some (.placeCup p a n)) :
    a < i ∧ ∃ c, (r.exprLegs K a).bind (fun la => splitItems r.program n la.2) = some c ∧
      Record.xAt Cat K r i = .comp (Record.xAt Cat K r a)
        (.tensor (Cat.idPorts r.program (Cat.ports r.program c.1))
          (.tensor (.cup (Cat.flatAddr r.program p, false)) (Cat.idPorts r.program (Cat.ports r.program c.2)))) := by
  obtain ⟨c0, hc, -⟩ := hw
  obtain ⟨hi, he'⟩ := List.getElem?_eq_some_iff.mp he
  have hc' := hc
  rw [plusAt_eq _ _ _ _ _ hi, he'] at hc'
  simp only [PlusCatalogue.nodePlus, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hc'
  obtain ⟨x, hx, la, hla, c, hsp, rfl⟩ := hc'
  by_cases ha : a < i
  · simp only [ha, ↓reduceIte] at hx
    refine ⟨ha, c, by simp [hla, hsp], ?_⟩
    simp [Record.xAt, hc, hx]
  · simp only [ha, ↓reduceIte] at hx; cases hx

/-- **The step of a cup placed in a front, at its disc and its construction (C1)**: from the invariant of its node at
the same disc, the letters of the identities beside the cup and of the cup read at the target of the disc (`hchild`),
and the invariant at its local tensor in its port (`hport`). -/
theorem Record.nodeInv_placeCup {i o p a n : ℕ} (he : r.exprs[i]? = some (.placeCup p a n))
    (hw : WrapNodeAt Cat K r i o)
    (ih : ∀ a', a' < i → ∀ o', WrapNodeAt Cat K r a' o' → 𝐈𝐧𝐯 a' o')
    (hact : ∀ t, act t 1 = 1) (hone : ∀ a, act 1 a = a)
    (he0 : Blank T X (𝐖) (flatten Cat r.program (.ident [])))
    (hchild : ∀ (g : CExpr P.R.signature), Record.xAt Cat K r i = .comp (Record.xAt Cat K r a) g →
      𝐎 (Record.xAt Cat K r a) = 𝐎 g ∧
      ∀ Pth F σ E', Record.DLinkDisc Cat K r leg cands ext Δr i o Pth F σ E' →
      ∃ σa Ea, Record.DLinkDisc Cat K r leg cands ext Δr a o Pth F σa Ea ∧
        (∀ (k : ℕ) (x : (ℕ × ℕ) × Bool), (runSrc (𝐖) g (o + leafCount (Record.xAt Cat K r a)))[k]? = some x →
          U x.1 → ∃ z, ((runTgt (𝐖) (𝐅 F) (compressedBase (𝐜𝐃) Pth 0))[σa k]?).map Prod.fst = some z ∧
            𝐰 z (𝐌 x.1) 1) ∧
        (∀ (k : ℕ) (x : (ℕ × ℕ) × Bool), (runTgt (𝐖) g (o + leafCount (Record.xAt Cat K r a)))[k]? = some x →
          U x.1 → ∃ z, ((runTgt (𝐖) (𝐅 F) (compressedBase (𝐜𝐃) Pth 0))[σ k]?).map Prod.fst = some z ∧
            𝐰 (𝐌 x.1) z 1))
    (hconv : ∀ Pth Bimg Bpost σ E', Record.DLinkBody Cat K r leg cands ext Δr i o Pth Bimg Bpost σ E' →
      ∃ (F : Disc Letter (Section14Composite.Piece P)) (E'' : List LetterEntry), Bimg = .disc F .nil ∧
        Record.DLinkDisc Cat K r leg cands ext Δr i o (Pth ++ [Step.tens_l]) F σ E'')
    (hport : Record.NodeInvPort Cat K r leg cands ext extMap T code act 𝐈 𝐎 X passes U yT yD Δr i o) :
    𝐈𝐧𝐯 i o := by
  obtain ⟨ha, c, -, hx⟩ := Record.xAt_placeCup hw he
  have hoL : Record.childOff Cat K r i [Step.compL] o = o := by
    simp [Record.childOff, hx, compressedBase]
  obtain ⟨-, hwa⟩ := Record.childAt Cat K r hw he WrapChild.placeCup
  obtain ⟨hout, hch⟩ := hchild _ hx
  have hi₁ := IsIdTree.idPorts Cat r.program (Cat.ports r.program c.1)
  have hi₂ := IsIdTree.idPorts Cat r.program (Cat.ports r.program c.2)
  have hdisc := Record.nodeInvDisc_absorb ⟨ha, hx⟩ hact hone hout
    (by simp [OccFree, occFree_idPorts]) (by simp [compPairs, hi₁.compPairs_nil, hi₂.compPairs_nil])
    (fun e he => by
      simp only [leavesFrom, List.mem_append, List.mem_singleton] at he
      rcases he with he | he | he
      · exact hi₁.leaves _ e he
      · subst he; simp
      · exact hi₂.leaves _ e he) hch (hoL ▸ (ih a ha _ hwa).1)
  exact ⟨hdisc, Record.nodeInvBody_of_disc hact he0 hconv hdisc, hport⟩

end SymPlGH.Paper.Section14Record

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.Evaluation.Odd.Record SymPlGH.NativeOwner
open SymPlGH.Evaluation.Odd.Record.EvenProg (inPC outPC)
open SymPlGH.Paper.Section14Composite SymPlGH.Paper.Decorations

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit} {r : Record}
  {leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature} {cands : Bool → List Letter}
  {ext : ExtLetterEs} {extMap : ℕ → ℕ → ℕ → List ℕ → ℕ × ℕ → Option (ℕ × ℕ)}
  {RT : RecordDatum P.L} {H : Type} [Group H] {T : LiftedLetters RT P.R.letters H} {d : ℕ}
  {code : RT.Perms ↪ Fin d} {act : H → RT.Perms → RT.Perms}
  {X : CompressedExpansion P.R.signature} {passes : ℕ → ℕ × Bool → ℕ × Bool → ℕ → Prop} {U : ℕ × ℕ → Prop}
  {yT yD : List (Fin d)} {Δr : Disc Letter (Section14Composite.Piece P)}

set_option quotPrecheck false
set_option hygiene false

local notation "𝐖" => Cat.plusProgram r.program
local notation "𝐊" => plusKinds Cat r.program
local notation "𝐜𝐃" => flatten Cat r.program (Δr.term (𝐊))
local notation "𝐅" => fun (t : Disc Letter (Section14Composite.Piece P)) => flatten Cat r.program (t.term 𝐊)
local notation "𝐈" => inPC T X (𝐖)
local notation "𝐎" => outPC T X (𝐖)
local notation "𝐌" => Record.letterMapD' Cat K r leg cands ext extMap 𝐜𝐃
local notation "𝐍" => NodeSim T code act 𝐈 𝐎 X (𝐖) passes 𝐌 U (Record.plusD Cat K r) (𝐜𝐃) yT yD
local notation "𝐒" => NodeSimS T code act 𝐈 𝐎 X (𝐖) passes 𝐌 U (Record.plusD Cat K r) (𝐜𝐃) yT yD
local notation "𝐈𝐧𝐯" => Record.NodeInv Cat K r leg cands ext extMap T code act 𝐈 𝐎 X passes U yT yD Δr

/-- **The expansion of a bend standing in `D⁺`**: the cups of the dual ports beside the identities of the rest, then the
identities of the dual ports beside the expansion of its node. -/
theorem Record.xAt_bend {i o a n : ℕ} (hw : WrapNodeAt Cat K r i o) (he : r.exprs[i]? = some (.bend a n)) :
    a < i ∧ ∃ c, (r.exprLegs K a).bind (fun la => splitItems r.program n la.1) = some c ∧
      Record.xAt Cat K r i = .comp
        (.tensor (Cat.cupPorts r.program (dualPorts (Cat.ports r.program c.1)))
          (Cat.idPorts r.program (Cat.ports r.program c.2)))
        (.tensor (Cat.idPorts r.program (dualPorts (Cat.ports r.program c.1))) (Record.xAt Cat K r a)) := by
  obtain ⟨c0, hc, -⟩ := hw
  obtain ⟨hi, he'⟩ := List.getElem?_eq_some_iff.mp he
  have hc' := hc
  rw [plusAt_eq _ _ _ _ _ hi, he'] at hc'
  simp only [PlusCatalogue.nodePlus, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hc'
  obtain ⟨x, hx, la, hla, c, hsp, rfl⟩ := hc'
  by_cases ha : a < i
  · simp only [ha, ↓reduceIte] at hx
    refine ⟨ha, c, by simp [hla, hsp], ?_⟩
    simp [Record.xAt, hc, hx]
  · simp only [ha, ↓reduceIte] at hx; cases hx

/-- **The parts of a bend** are a disc alone where it has a disc. -/
theorem Record.partsAt'_bend {i a n : ℕ} (he : r.exprs[i]? = some (.bend a n))
    {Δ : Disc Letter (Section14Composite.Piece P)} (hd : (Record.partsAt' Cat leg cands K r i).disc = some Δ) :
    Record.partsAt' Cat leg cands K r i = discParts Δ := by
  obtain ⟨hi, he'⟩ := List.getElem?_eq_some_iff.mp he
  have hP : Record.partsAt' Cat leg cands K r i = nodeParts Cat r.program leg K (r.exprLegs K) (Record.gapPlan Cat K r)
      (Record.envParts' Cat leg cands K r i) i (.bend a n) := by
    rw [partsAt'_eq_env Cat leg cands K r i hi, he',
      nodePartsWith_of_ne _ _ _ _ _ _ _ _ _ _ (by intro _ _ _ _ h; cases h)]
  rw [hP] at hd ⊢
  simp only [nodeParts] at hd ⊢
  split at hd
  · simp only [discParts, Option.some.injEq] at hd; subst hd; rfl
  · cases hd

/-- **The step of a bend**: its parts are a disc alone (a construction (C1) with the cups of the dual ports beside the
identities of the rest in its port, and the legs of the dual ports beside the disc of its node); from the simulations
of the two arms of its expansion at the two parts of that construction after the cups placed later (`hdec`). -/
theorem Record.nodeInv_bend {i o a n : ℕ} (he : r.exprs[i]? = some (.bend a n)) (hw : WrapNodeAt Cat K r i o)
    (hact : ∀ t, act t 1 = 1) (hone : ∀ a, act 1 a = a)
    (hcup : ∀ C, CupImg 𝐊 C → BendsListed Cat (C.term 𝐊) →
      Blank T X (𝐖) (𝐅 C) ∧ ∀ o', (runTgt (𝐖) (𝐅 C) o').length = (C.front 𝐊).length)
    (hbr : BendsListed Cat (Δr.term 𝐊))
    (he0 : Blank T X (𝐖) (flatten Cat r.program (.ident [])))
    (hdec : ∀ (f g : CExpr P.R.signature), Record.xAt Cat K r i = .comp f g →
      ∀ Pth F σ E', Record.DLinkDisc Cat K r leg cands ext Δr i o Pth F σ E' →
      ∃ (G : Disc Letter (Section14Composite.Piece P)) (Wp : List Step) (s σG : ℕ → ℕ) (q : Word)
        (lam : Term Letter (Section14Composite.Piece P)) (B : Body Letter (Section14Composite.Piece P)),
        EndWrap 𝐊 G F Wp s ∧ G = .local q (some lam) B ∧
        (∀ k < (runTgt (𝐖) (Record.xAt Cat K r i) o).length, σ k = s (σG k)) ∧
        (∀ iT vbT lT, PosAtL 𝐎 1 (Record.plusD Cat K r) f o iT vbT lT →
          ∀ iD vbD lD, PosAtL 𝐎 1 (𝐜𝐃) (flatten Cat r.program lam) (compressedBase (𝐜𝐃) (Pth ++ Wp) 0) iD vbD lD →
          lT = lD → 𝐍 f (flatten Cat r.program lam) o (compressedBase (𝐜𝐃) (Pth ++ Wp) 0) vbT vbD lT lD ∧
            inLettersC X (𝐖) f = inLettersC X (𝐖) (flatten Cat r.program lam) ∧
            𝐎 f = 𝐎 (flatten Cat r.program lam)) ∧
        (∀ iT vbT lT, PosAtL 𝐎 1 (Record.plusD Cat K r) g (o + leafCount f) iT vbT lT →
          ∀ iD vbD lD, PosAtL 𝐎 1 (𝐜𝐃) (flatten Cat r.program (B.term 𝐊))
            (compressedBase (𝐜𝐃) (Pth ++ Wp) 0 + leafCount (flatten Cat r.program lam)) iD vbD lD →
          lT = lD → 𝐒 σG g (flatten Cat r.program (B.term 𝐊)) (o + leafCount f)
            (compressedBase (𝐜𝐃) (Pth ++ Wp) 0 + leafCount (flatten Cat r.program lam)) vbT vbD lT lD ∧
            𝐎 g = 𝐎 (flatten Cat r.program (B.term 𝐊))))
    (hconv : ∀ Pth Bimg Bpost σ E', Record.DLinkBody Cat K r leg cands ext Δr i o Pth Bimg Bpost σ E' →
      ∃ (F : Disc Letter (Section14Composite.Piece P)) (E'' : List LetterEntry), Bimg = .disc F .nil ∧
        Record.DLinkDisc Cat K r leg cands ext Δr i o (Pth ++ [Step.tens_l]) F σ E'') :
    𝐈𝐧𝐯 i o := by
  obtain ⟨-, c, -, hx⟩ := Record.xAt_bend hw he
  have hinv := Record.nodeInvDisc_lam hx hact hone hcup hbr he0 (hdec _ _ hx)
  rcases hd : (Record.partsAt' Cat leg cands K r i).disc with _ | Δ
  · refine ⟨hinv, ?_, ?_⟩
    · intro _ _ _ _ _ _ _ _ _ hl
      obtain ⟨F, E'', -, Δ', hΔ', -⟩ := hconv _ _ _ _ _ hl
      rw [hd] at hΔ'; cases hΔ'
    · intro _ _ _ _ _ _ hl
      obtain ⟨ht, -⟩ := hl
      have : (Record.partsAt' Cat leg cands K r i).port = none := by
        obtain ⟨hi, he'⟩ := List.getElem?_eq_some_iff.mp he
        rw [partsAt'_eq_env Cat leg cands K r i hi, he',
          nodePartsWith_of_ne _ _ _ _ _ _ _ _ _ _ (by intro _ _ _ _ h; cases h)]
        simp only [nodeParts]
        split <;> rfl
      rw [this] at ht; cases ht
  · exact Record.nodeInv_of_discParts (Record.partsAt'_bend he hd) hact he0 hconv hinv

end SymPlGH.Paper.Section14Record
