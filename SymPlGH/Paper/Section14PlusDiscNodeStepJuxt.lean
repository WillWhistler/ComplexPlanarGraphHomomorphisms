module

public import SymPlGH.Paper.Section14PlusDiscNodeStepBody
public import SymPlGH.Paper.Section14PlusDiscLetterMapScalar
public import SymPlGH.Paper.Section14PlusDiscFamilySurfRun
public import SymPlGH.Paper.Section14PlusDiscNodeWrapListed

/-!
# The step of a juxtaposition and of a tensor product of maps, at their discs (Section 14.10, Lemma 14.47)

The disc of a juxtaposition or of a tensor product of maps of the nodes `a` and `b` is the construction (C1) without a
local tensor of the discs of `a` and `b`; after the cups placed later it is that construction, with cups in the two
discs, inside cups placed around it (`EndWrap`). Its expansion is `x_a ⊗ x_b`. The invariants of the discs of `a` and
`b` give the simulation of the tensor product (`NodeSimS.juxtDisc`), which carries over to the disc with the cups around
it (`EndWrap.nodeSimS`): `Record.nodeInvDisc_tensor`, and the two kinds `Record.nodeInvDisc_juxt`,
`Record.nodeInvDisc_mtensor`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.Evaluation.Odd.Record SymPlGH.NativeOwner
open SymPlGH.Evaluation.Odd.Record.EvenProg (inPC outPC)
open SymPlGH.Paper.Section14Composite SymPlGH.Paper.Decorations

section Expansion

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit} {r : Record}

/-- **The expansion of a juxtaposition standing in `D⁺`** is the tensor product of the expansions of its two nodes,
both earlier nodes. -/
theorem Record.xAt_juxt {i o a b : ℕ} (hw : WrapNodeAt Cat K r i o) (he : r.exprs[i]? = some (.juxt a b)) :
    a < i ∧ b < i ∧ Record.xAt Cat K r i = .tensor (Record.xAt Cat K r a) (Record.xAt Cat K r b) := by
  obtain ⟨c, hc, -⟩ := hw
  obtain ⟨hi, he'⟩ := List.getElem?_eq_some_iff.mp he
  have hc' := hc
  rw [plusAt_eq _ _ _ _ _ hi, he'] at hc'
  simp only [PlusCatalogue.nodePlus, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hc'
  obtain ⟨x, hx, y, hy, rfl⟩ := hc'
  by_cases ha : a < i
  · by_cases hb : b < i
    · rw [if_pos ha] at hx
      rw [if_pos hb] at hy
      refine ⟨ha, hb, ?_⟩
      simp [Record.xAt, hc, hx, hy]
    · rw [if_neg hb] at hy; cases hy
  · rw [if_neg ha] at hx; cases hx

/-- **The expansion of a tensor product of maps standing in `D⁺`** is the tensor product of the expansions of its two
nodes, both earlier nodes. -/
theorem Record.xAt_mtensor {i o a b : ℕ} (hw : WrapNodeAt Cat K r i o) (he : r.exprs[i]? = some (.mtensor a b)) :
    a < i ∧ b < i ∧ Record.xAt Cat K r i = .tensor (Record.xAt Cat K r a) (Record.xAt Cat K r b) := by
  obtain ⟨c, hc, -⟩ := hw
  obtain ⟨hi, he'⟩ := List.getElem?_eq_some_iff.mp he
  have hc' := hc
  rw [plusAt_eq _ _ _ _ _ hi, he'] at hc'
  simp only [PlusCatalogue.nodePlus, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hc'
  obtain ⟨x, hx, y, hy, rfl⟩ := hc'
  by_cases ha : a < i
  · by_cases hb : b < i
    · rw [if_pos ha] at hx
      rw [if_pos hb] at hy
      refine ⟨ha, hb, ?_⟩
      simp [Record.xAt, hc, hx, hy]
    · rw [if_neg hb] at hy; cases hy
  · rw [if_neg ha] at hx; cases hx

/-- The leaf of the first arm of a tensor product standing at the leaf `o`. -/
theorem Record.childOff_tens_l {i o : ℕ} {x y : CExpr P.R.signature} (hx : Record.xAt Cat K r i = .tensor x y) :
    Record.childOff Cat K r i [Step.tens_l] o = o := by
  simp [Record.childOff, hx, compressedBase]

/-- The leaf of the second arm of a tensor product standing at the leaf `o`. -/
theorem Record.childOff_tens_r {i o : ℕ} {x y : CExpr P.R.signature} (hx : Record.xAt Cat K r i = .tensor x y) :
    Record.childOff Cat K r i [Step.tens_r] o = o + leafCount x := by
  simp [Record.childOff, hx, compressedBase]

end Expansion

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

/-- **The step of a tensor product of two nodes at its disc** (a juxtaposition, a tensor product of maps): from the
invariants of the discs of the two nodes and the places of the two discs in the disc of the node after the cups placed
later (`hdec`: the construction (C1) of the two discs inside cups placed around it), the invariant of its disc. -/
theorem Record.nodeInvDisc_tensor {i o a b : ℕ}
    (hxc : a < i ∧ b < i ∧ Record.xAt Cat K r i = .tensor (Record.xAt Cat K r a) (Record.xAt Cat K r b))
    (hact : ∀ t, act t 1 = 1) (hone : ∀ a, act 1 a = a)
    (hcup : ∀ C, CupImg 𝐊 C → BendsListed Cat (C.term 𝐊) →
      Blank T X (𝐖) (𝐅 C) ∧ ∀ o', (runTgt (𝐖) (𝐅 C) o').length = (C.front 𝐊).length)
    (he0 : Blank T X (𝐖) (flatten Cat r.program (.ident [])))
    (hv : Δr.Valid 𝐊) (hd : PartsDen Cat r.program (Δr.term 𝐊))
    (hdec : ∀ Pth F σ E', Record.DLinkDisc Cat K r leg cands ext Δr i o Pth F σ E' →
      ∃ (G : Disc Letter (Section14Composite.Piece P)) (Wp : List Step) (s : ℕ → ℕ)
        (Fa Fb : Disc Letter (Section14Composite.Piece P)) (σa σb : ℕ → ℕ) (Ea Eb : List LetterEntry) (q : Word),
        EndWrap 𝐊 G F Wp s ∧ G = .local q none (.disc Fa (.disc Fb .nil)) ∧
        (∀ k < (runTgt (𝐖) (Record.xAt Cat K r i) o).length,
          σ k = s (tensorσ (runTgt (𝐖) (Record.xAt Cat K r a) o).length (Fa.front 𝐊).length σa σb k)) ∧
        Record.DLinkDisc Cat K r leg cands ext Δr a (Record.childOff Cat K r i [Step.tens_l] o)
          (Pth ++ Wp ++ [Step.tens_l]) Fa σa Ea ∧
        Record.DLinkDisc Cat K r leg cands ext Δr b (Record.childOff Cat K r i [Step.tens_r] o)
          (Pth ++ Wp ++ [Step.tens_r, Step.tens_l]) Fb σb Eb)
    (hIa : Record.NodeInvDisc Cat K r leg cands ext extMap T code act 𝐈 𝐎 X passes U yT yD Δr a
      (Record.childOff Cat K r i [Step.tens_l] o))
    (hIb : Record.NodeInvDisc Cat K r leg cands ext extMap T code act 𝐈 𝐎 X passes U yT yD Δr b
      (Record.childOff Cat K r i [Step.tens_r] o)) :
    Record.NodeInvDisc Cat K r leg cands ext extMap T code act 𝐈 𝐎 X passes U yT yD Δr i o := by
  intro iT vbT lT hT Pth F σ E' hlink iD vbD lD hD hl
  obtain ⟨ha, hb, hx⟩ := hxc
  obtain ⟨G, Wp, s, Fa, Fb, σa, σb, Ea, Eb, q, hwr, rfl, hag, hla, hlb⟩ := hdec Pth F σ E' hlink
  obtain ⟨Δ, -, hfam, -, -⟩ := hlink
  have hfamA : FamDiscAt Δr (Pth ++ Wp ++ [Step.tens_l]) Fa := by
    obtain ⟨_, -, h, -, -⟩ := hla; exact h
  have hcupB : ∀ C, CupImg 𝐊 C → BendsListed Cat (C.term 𝐊) → Blank T X (𝐖) (𝐅 C) :=
    fun C hC hb => (hcup C hC hb).1
  have hbF : BendsListed Cat (F.term 𝐊) :=
    FamDiscAt.bendsListed hfam (BendsListed.of_targets Cat fun a ha => (hd.1 a ha).2.2)
  have hF := famDiscAt_compressedSub (Cat := Cat) (r := r) hfam
  have hsubG : compressedSub (𝐜𝐃) (Pth ++ Wp) =
      some (𝐅 (.local q none (.disc Fa (.disc Fb .nil)))) := by
    rw [compressedSub_append_bind, hF]; exact EndWrap.sub hwr
  have hbaseG : compressedBase (𝐜𝐃) (Pth ++ Wp) 0 =
      compressedBase (𝐅 F) Wp (compressedBase (𝐜𝐃) Pth 0) :=
    compressedBase_append_of _ _ _ _ _ hF
  obtain ⟨iG, hG⟩ := EndWrap.posAtL_L hcupB he0 hwr hbF _ _ _ _ hD
  rw [← hbaseG] at hG
  have hGt : 𝐅 (.local q none (.disc Fa (.disc Fb .nil))) =
      .tensor (𝐅 Fa) (.tensor (𝐅 Fb) (flatten Cat r.program (.ident []))) := rfl
  rw [hGt] at hG hsubG
  have hbL : compressedBase (𝐜𝐃) (Pth ++ Wp ++ [Step.tens_l]) 0 = compressedBase (𝐜𝐃) (Pth ++ Wp) 0 := by
    rw [compressedBase_append_of _ _ _ _ _ hsubG]; simp [compressedBase]
  have hbR : compressedBase (𝐜𝐃) (Pth ++ Wp ++ [Step.tens_r, Step.tens_l]) 0 =
      compressedBase (𝐜𝐃) (Pth ++ Wp) 0 + leafCount (𝐅 Fa) := by
    rw [compressedBase_append_of _ _ _ _ _ hsubG]; simp [compressedBase]
  have hoL := Record.childOff_tens_l (o := o) hx
  have hoR := Record.childOff_tens_r (o := o) hx
  rw [hx] at hT
  have hpost : 𝐎 (flatten Cat r.program (.ident [] : Term Letter (Section14Composite.Piece P))) = 1 := he0.2.1
  -- the second node at its disc
  have hB := hIb _ _ _ (hoR ▸ hT.tens_r) _ _ _ _ hlb _ _ _ (hbR ▸ hG.tens_r.tens_l)
    (by rw [hpost]; simp [permLift, hl])
  rw [hoR, hbR] at hB
  -- the first node at its disc
  have hlA : permLift (𝐎 (Record.xAt Cat K r b)) lT =
      permLift (𝐎 (.tensor (𝐅 Fb) (flatten Cat r.program (.ident [])))) lD := by
    rw [outPC_tensor, hpost, one_mul, hB.2.2, hl]
  have hA := hIa _ _ _ (hoL ▸ hT.tens_l) _ _ _ _ hla _ _ _ (hbL ▸ hG.tens_l) hlA
  rw [hoL, hbL] at hA
  have hB1 := hB.1
  rw [hpost] at hB1
  have hB1' : NodeSimS T code act 𝐈 𝐎 X (𝐖) passes
      (Record.letterMapD' Cat K r leg cands ext extMap 𝐜𝐃) U (Record.plusD Cat K r) (𝐜𝐃) yT yD σb
      (Record.xAt Cat K r b) (𝐅 Fb) (o + leafCount (Record.xAt Cat K r a))
      (compressedBase (𝐜𝐃) (Pth ++ Wp) 0 + leafCount (𝐅 Fa)) (vbT + nVars (Record.xAt Cat K r a))
      (vbD + nVars (𝐅 Fa)) lT (permLift (𝐎 (Cat.idPorts r.program [])) lD) := by
    have h1 : permLift (𝐎 (Cat.idPorts r.program [])) lD = permLift 1 lD := by
      rw [show Cat.idPorts r.program [] = flatten Cat r.program (.ident [] : Term Letter (Section14Composite.Piece P))
        from rfl, hpost]
    rw [h1]; exact hB1
  have hin : 𝐈 (Record.xAt Cat K r a) = 𝐈 (𝐅 Fa) := by simp only [inPC, hA.2.1]
  have hcomp := NodeSimS.juxtDisc (ws₀ := r.program) hact hA.1 hB1' hA.2.1 (by rw [hin, hlA]; rfl)
    (by rw [hin, hA.2.2, hlA]; rfl)
  have hwrap := EndWrap.nodeSimS_L hact hone hcup he0 hwr hbF (compressedBase (𝐜𝐃) Pth 0)
    (by rw [← hbaseG]; exact hcomp)
  obtain ⟨hlI, hlO⟩ := EndWrap.letters_L hcupB he0 hwr hbF
  have hlenA : (runTgt (𝐖) (𝐅 Fa) (compressedBase (𝐜𝐃) (Pth ++ Wp) 0)).length = (Fa.front 𝐊).length :=
    FamDiscAt.front_length hfamA hv hd _
  rw [hx] at hag ⊢
  refine ⟨hwrap.congr_σ_lt fun k hk => by rw [hag k hk, hlenA]; rfl, ?_, ?_⟩
  · rw [hlI]
    show _ = inLettersC X (𝐖) (𝐅 Fa) ++ (inLettersC X (𝐖) (𝐅 Fb) ++
      inLettersC X (𝐖) (flatten Cat r.program (.ident [] : Term Letter (Section14Composite.Piece P))))
    rw [he0.1, List.append_nil]
    simp only [inLettersC, hA.2.1, hB.2.1]
  · rw [hlO]
    show _ = 𝐎 (.tensor (𝐅 Fa) (.tensor (𝐅 Fb) (flatten Cat r.program (.ident []))))
    rw [outPC_tensor, outPC_tensor, outPC_tensor, hpost, one_mul, hA.2.2, hB.2.2]

/-- **The step of a juxtaposition at its disc** (`Record.nodeInvDisc_tensor`). -/
theorem Record.nodeInvDisc_juxt {i o a b : ℕ} (hw : WrapNodeAt Cat K r i o) (he : r.exprs[i]? = some (.juxt a b))
    (hact : ∀ t, act t 1 = 1) (hone : ∀ a, act 1 a = a)
    (hcup : ∀ C, CupImg 𝐊 C → BendsListed Cat (C.term 𝐊) →
      Blank T X (𝐖) (𝐅 C) ∧ ∀ o', (runTgt (𝐖) (𝐅 C) o').length = (C.front 𝐊).length)
    (he0 : Blank T X (𝐖) (flatten Cat r.program (.ident [])))
    (hv : Δr.Valid 𝐊) (hd : PartsDen Cat r.program (Δr.term 𝐊))
    (hdec : ∀ Pth F σ E', Record.DLinkDisc Cat K r leg cands ext Δr i o Pth F σ E' →
      ∃ (G : Disc Letter (Section14Composite.Piece P)) (Wp : List Step) (s : ℕ → ℕ)
        (Fa Fb : Disc Letter (Section14Composite.Piece P)) (σa σb : ℕ → ℕ) (Ea Eb : List LetterEntry) (q : Word),
        EndWrap 𝐊 G F Wp s ∧ G = .local q none (.disc Fa (.disc Fb .nil)) ∧
        (∀ k < (runTgt (𝐖) (Record.xAt Cat K r i) o).length,
          σ k = s (tensorσ (runTgt (𝐖) (Record.xAt Cat K r a) o).length (Fa.front 𝐊).length σa σb k)) ∧
        Record.DLinkDisc Cat K r leg cands ext Δr a (Record.childOff Cat K r i [Step.tens_l] o)
          (Pth ++ Wp ++ [Step.tens_l]) Fa σa Ea ∧
        Record.DLinkDisc Cat K r leg cands ext Δr b (Record.childOff Cat K r i [Step.tens_r] o)
          (Pth ++ Wp ++ [Step.tens_r, Step.tens_l]) Fb σb Eb)
    (hIa : Record.NodeInvDisc Cat K r leg cands ext extMap T code act 𝐈 𝐎 X passes U yT yD Δr a
      (Record.childOff Cat K r i [Step.tens_l] o))
    (hIb : Record.NodeInvDisc Cat K r leg cands ext extMap T code act 𝐈 𝐎 X passes U yT yD Δr b
      (Record.childOff Cat K r i [Step.tens_r] o)) :
    Record.NodeInvDisc Cat K r leg cands ext extMap T code act 𝐈 𝐎 X passes U yT yD Δr i o :=
  Record.nodeInvDisc_tensor (Record.xAt_juxt hw he) hact hone hcup he0 hv hd hdec hIa hIb

/-- **The step of a tensor product of maps at its disc** (`Record.nodeInvDisc_tensor`). -/
theorem Record.nodeInvDisc_mtensor {i o a b : ℕ} (hw : WrapNodeAt Cat K r i o)
    (he : r.exprs[i]? = some (.mtensor a b))
    (hact : ∀ t, act t 1 = 1) (hone : ∀ a, act 1 a = a)
    (hcup : ∀ C, CupImg 𝐊 C → BendsListed Cat (C.term 𝐊) →
      Blank T X (𝐖) (𝐅 C) ∧ ∀ o', (runTgt (𝐖) (𝐅 C) o').length = (C.front 𝐊).length)
    (he0 : Blank T X (𝐖) (flatten Cat r.program (.ident [])))
    (hv : Δr.Valid 𝐊) (hd : PartsDen Cat r.program (Δr.term 𝐊))
    (hdec : ∀ Pth F σ E', Record.DLinkDisc Cat K r leg cands ext Δr i o Pth F σ E' →
      ∃ (G : Disc Letter (Section14Composite.Piece P)) (Wp : List Step) (s : ℕ → ℕ)
        (Fa Fb : Disc Letter (Section14Composite.Piece P)) (σa σb : ℕ → ℕ) (Ea Eb : List LetterEntry) (q : Word),
        EndWrap 𝐊 G F Wp s ∧ G = .local q none (.disc Fa (.disc Fb .nil)) ∧
        (∀ k < (runTgt (𝐖) (Record.xAt Cat K r i) o).length,
          σ k = s (tensorσ (runTgt (𝐖) (Record.xAt Cat K r a) o).length (Fa.front 𝐊).length σa σb k)) ∧
        Record.DLinkDisc Cat K r leg cands ext Δr a (Record.childOff Cat K r i [Step.tens_l] o)
          (Pth ++ Wp ++ [Step.tens_l]) Fa σa Ea ∧
        Record.DLinkDisc Cat K r leg cands ext Δr b (Record.childOff Cat K r i [Step.tens_r] o)
          (Pth ++ Wp ++ [Step.tens_r, Step.tens_l]) Fb σb Eb)
    (hIa : Record.NodeInvDisc Cat K r leg cands ext extMap T code act 𝐈 𝐎 X passes U yT yD Δr a
      (Record.childOff Cat K r i [Step.tens_l] o))
    (hIb : Record.NodeInvDisc Cat K r leg cands ext extMap T code act 𝐈 𝐎 X passes U yT yD Δr b
      (Record.childOff Cat K r i [Step.tens_r] o)) :
    Record.NodeInvDisc Cat K r leg cands ext extMap T code act 𝐈 𝐎 X passes U yT yD Δr i o :=
  Record.nodeInvDisc_tensor (Record.xAt_mtensor hw he) hact hone hcup he0 hv hd hdec hIa hIb

end SymPlGH.Paper.Section14Record
