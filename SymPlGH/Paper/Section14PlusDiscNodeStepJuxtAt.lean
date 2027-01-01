module

public import SymPlGH.Paper.Section14PlusDiscNodeStepJuxtPort
public import SymPlGH.Paper.Section14PlusDiscNodeStepAt
public import SymPlGH.Paper.Section14PlusDiscNodeChildExact
public import SymPlGH.Paper.Section14PlusDiscNodeTyping

/-!
# The steps of a juxtaposition and of a tensor product of maps at the disc of the root (Section 14.10, Lemma 14.47)

At the disc of the root, valid and with parts denoting their values, the cups placed at the ends of a front are blank
(`EndWrap.nodeSimS_at`); the discs of the two nodes stand in the inner image of the disc of the node with their own
histories (`Record.dLink_child_juxt_exact`, `Record.dLink_child_mtensor_exact`), and the targets of the expansions are
as long as the fronts of the discs (`Record.nodeLetters_disc`). So the steps of the two kinds at their discs
(`Record.nodeInvDisc_juxt_at`, `Record.nodeInvDisc_mtensor_at`) and at their local tensors in their ports
(`Record.nodeInvPort_mtensor_at`) need only the invariants of the two nodes.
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
  {passes : ℕ → ℕ × Bool → ℕ × Bool → ℕ → Prop} {U : ℕ × ℕ → Prop}
  {yT yD : List (Fin d)} {Δr : Disc Letter (Section14Composite.Piece P)}
  {dimE : ℕ → ℕ} {wk : ℕ → Word} {m : ℕ}

set_option quotPrecheck false
set_option hygiene false

local notation "X" => P.X
local notation "𝐖" => Cat.plusProgram r.program
local notation "𝐊" => plusKinds Cat r.program
local notation "𝐜𝐃" => flatten Cat r.program (Δr.term (𝐊))
local notation "𝐅" => fun (t : Disc Letter (Section14Composite.Piece P)) => flatten Cat r.program (t.term 𝐊)
local notation "𝐈" => inPC T P.X (𝐖)
local notation "𝐎" => outPC T P.X (𝐖)
local notation "rleg" => Cat.stdLegS r.program (Record.fwdOut Cat K r) (Record.runStarts Cat K r)

/-- **The step of a tensor product of two nodes at its disc, at the disc of the root**: from the invariants of the discs
of the two nodes, their places in the inner image of the disc of the node (`hdec`, in the form of
`Record.dLink_child_juxt_exact`) and the typing of the expansions and the parts. -/
theorem Record.nodeInvDisc_tensor_at {i o a b : ℕ}
    (hxc : a < i ∧ b < i ∧ Record.xAt Cat K r i = .tensor (Record.xAt Cat K r a) (Record.xAt Cat K r b))
    (hwa : ∃ c, r.plusAt Cat (rleg) K a = some c) (hwb : ∃ c, r.plusAt Cat (rleg) K b = some c)
    (hai : a < r.exprs.length) (hbi : b < r.exprs.length)
    (hact : ∀ t, act t 1 = 1) (hone : ∀ a, act 1 a = a)
    (hσ : ∀ a : Letter, T.σ (P.X.letterOf (dualLetter a)) = (T.σ (P.X.letterOf a))⁻¹)
    (hvR : Δr.Valid 𝐊) (hdR : PartsDen Cat r.program (Δr.term 𝐊))
    (HD : ValueHyps Cat dimE K wk m leg r) (hnc : NoColourLegs Cat K r) (hrot : RotLaws Cat dimE K)
    (hS : SeamWiresExist Cat r.program cands)
    (hdec : ∀ Pth F σ E', Record.DLinkDisc Cat K r leg cands ext Δr i o Pth F σ E' →
      ∃ (da db G : Disc Letter (Section14Composite.Piece P)) (Wp : List Step) (s σG : ℕ → ℕ)
        (Fa Fb : Disc Letter (Section14Composite.Piece P)) (τa τb : ℕ → ℕ) (Ea Eb : List LetterEntry),
        (Record.partsAt' Cat leg cands K r a).disc = some da ∧ (Record.partsAt' Cat leg cands K r b).disc = some db ∧
        EndWrap (𝐊) G F Wp s ∧ G = .local (da.port ++ (db.port ++ [])) none (.disc Fa (.disc Fb .nil)) ∧
        (∀ j < (da.front (𝐊)).length + (db.front (𝐊)).length, σ j = s (σG j)) ∧
        (∀ j, σG j = tensorσ (da.front (𝐊)).length (Fa.front (𝐊)).length τa τb j) ∧
        (∀ j < (da.front (𝐊)).length + (db.front (𝐊)).length, σG j < (G.front (𝐊)).length) ∧
        Record.DLinkDisc Cat K r leg cands ext Δr a (Record.childOff Cat K r i [Step.tens_l] o)
          (Pth ++ Wp ++ [Step.tens_l]) Fa τa Ea ∧
        Record.DLinkDisc Cat K r leg cands ext Δr b (Record.childOff Cat K r i [Step.tens_r] o)
          (Pth ++ Wp ++ [Step.tens_r, Step.tens_l]) Fb τb Eb)
    (hIa : Record.NodeInvDisc Cat K r leg cands ext extMap T code act 𝐈 𝐎 X passes U yT yD Δr a
      (Record.childOff Cat K r i [Step.tens_l] o))
    (hIb : Record.NodeInvDisc Cat K r leg cands ext extMap T code act 𝐈 𝐎 X passes U yT yD Δr b
      (Record.childOff Cat K r i [Step.tens_r] o)) :
    Record.NodeInvDisc Cat K r leg cands ext extMap T code act 𝐈 𝐎 X passes U yT yD Δr i o := by
  intro iT vbT lT hT Pth F σ E' hlink iD vbD lD hD hl
  obtain ⟨ha, hb, hx⟩ := hxc
  obtain ⟨da, db, G, Wp, s, σG, Fa, Fb, σa, σb, Ea, Eb, hda, hdb, hwr, rfl, hag, hσG, -, hla, hlb⟩ :=
    hdec Pth F σ E' hlink
  obtain ⟨Δ, -, hfam, -, -⟩ := hlink
  have hfamA : FamDiscAt Δr (Pth ++ Wp ++ [Step.tens_l]) Fa := by
    obtain ⟨_, -, h, -, -⟩ := hla; exact h
  have hdF : PartsDen Cat r.program (F.term 𝐊) := FamDiscAt.partsDen hfam hdR
  have hvF : F.Valid 𝐊 := FamDiscAt.valid hfam hvR
  have he0 := blank_emptyId Cat r.program T
  have hF := famDiscAt_compressedSub (Cat := Cat) (r := r) hfam
  have hsubG : compressedSub (𝐜𝐃) (Pth ++ Wp) =
      some (𝐅 (.local (da.port ++ (db.port ++ [])) none (.disc Fa (.disc Fb .nil)))) := by
    rw [compressedSub_append_bind, hF]; exact EndWrap.sub hwr
  have hbaseG : compressedBase (𝐜𝐃) (Pth ++ Wp) 0 =
      compressedBase (𝐅 F) Wp (compressedBase (𝐜𝐃) Pth 0) :=
    compressedBase_append_of _ _ _ _ _ hF
  obtain ⟨iG, hG⟩ := EndWrap.posAtL_at code hact hone hσ hwr hdF _ _ _ _ hD
  rw [← hbaseG] at hG
  have hGt : 𝐅 (.local (da.port ++ (db.port ++ [])) none (.disc Fa (.disc Fb .nil))) =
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
  have hB := hIb _ _ _ (hoR ▸ hT.tens_r) _ _ _ _ hlb _ _ _ (hbR ▸ hG.tens_r.tens_l)
    (by rw [hpost]; simp [permLift, hl])
  rw [hoR, hbR] at hB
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
  have hwrap := EndWrap.nodeSimS_at hact hone hσ hwr hvF hdF (compressedBase (𝐜𝐃) Pth 0)
    (by rw [← hbaseG]; exact hcomp)
  obtain ⟨hlI, hlO⟩ := EndWrap.letters_at code hact hone hσ hwr hdF
  have hlenA : (runTgt (𝐖) (𝐅 Fa) (compressedBase (𝐜𝐃) (Pth ++ Wp) 0)).length = (Fa.front 𝐊).length :=
    FamDiscAt.front_length hfamA hvR hdR _
  obtain ⟨ca, hca⟩ := hwa
  obtain ⟨cb, hcb⟩ := hwb
  have hta := (Record.nodeLetters_disc HD hnc hrot hS hai hca hda).2.2
  have htb := (Record.nodeLetters_disc HD hnc hrot hS hbi hcb hdb).2.2
  rw [hx]
  refine ⟨hwrap.congr_σ_lt fun k hk => ?_, ?_, ?_⟩
  · have hk' : k < (da.front 𝐊).length + (db.front 𝐊).length := by
      simp only [runTgt, List.length_append] at hk; rw [← hta o, ← htb (o + leafCount (Record.xAt Cat K r a))]
      exact hk
    rw [Function.comp_apply, hag k hk', hσG, hlenA, hta o]
  · rw [hlI]
    show _ = inLettersC X (𝐖) (𝐅 Fa) ++ (inLettersC X (𝐖) (𝐅 Fb) ++
      inLettersC X (𝐖) (flatten Cat r.program (.ident [] : Term Letter (Section14Composite.Piece P))))
    rw [he0.1, List.append_nil]
    simp only [inLettersC, hA.2.1, hB.2.1]
  · rw [hlO]
    show _ = 𝐎 (.tensor (𝐅 Fa) (.tensor (𝐅 Fb) (flatten Cat r.program (.ident []))))
    rw [outPC_tensor, outPC_tensor, outPC_tensor, hpost, one_mul, hA.2.2, hB.2.2]

/-- **The step of a juxtaposition at its disc, at the disc of the root.** -/
theorem Record.nodeInvDisc_juxt_at {i o a b : ℕ} (he : r.exprs[i]? = some (.juxt a b)) (hw : WrapNodeAt Cat K r i o)
    (hact : ∀ t, act t 1 = 1) (hone : ∀ a, act 1 a = a)
    (hσ : ∀ a : Letter, T.σ (P.X.letterOf (dualLetter a)) = (T.σ (P.X.letterOf a))⁻¹)
    (hvR : Δr.Valid 𝐊) (hdR : PartsDen Cat r.program (Δr.term 𝐊))
    (HD : ValueHyps Cat dimE K wk m leg r) (hnc : NoColourLegs Cat K r) (hrot : RotLaws Cat dimE K)
    (hS : SeamWiresExist Cat r.program cands)
    (hIa : Record.NodeInvDisc Cat K r leg cands ext extMap T code act 𝐈 𝐎 X passes U yT yD Δr a
      (Record.childOff Cat K r i [Step.tens_l] o))
    (hIb : Record.NodeInvDisc Cat K r leg cands ext extMap T code act 𝐈 𝐎 X passes U yT yD Δr b
      (Record.childOff Cat K r i [Step.tens_r] o)) :
    Record.NodeInvDisc Cat K r leg cands ext extMap T code act 𝐈 𝐎 X passes U yT yD Δr i o := by
  obtain ⟨hia, ⟨ca, hca, -⟩⟩ := Record.childAt Cat K r hw he WrapChild.juxtL
  obtain ⟨hib, ⟨cb, hcb, -⟩⟩ := Record.childAt Cat K r hw he WrapChild.juxtR
  have hi := (List.getElem?_eq_some_iff.mp he).1
  exact Record.nodeInvDisc_tensor_at (Record.xAt_juxt hw he) ⟨ca, hca⟩ ⟨cb, hcb⟩ (by omega) (by omega) hact hone hσ
    hvR hdR HD hnc hrot hS (fun _ _ _ _ h => Record.dLink_child_juxt_exact he h) hIa hIb

/-- **The step of a tensor product of maps at its disc, at the disc of the root.** -/
theorem Record.nodeInvDisc_mtensor_at {i o a b : ℕ} (he : r.exprs[i]? = some (.mtensor a b))
    (hw : WrapNodeAt Cat K r i o)
    (hact : ∀ t, act t 1 = 1) (hone : ∀ a, act 1 a = a)
    (hσ : ∀ a : Letter, T.σ (P.X.letterOf (dualLetter a)) = (T.σ (P.X.letterOf a))⁻¹)
    (hvR : Δr.Valid 𝐊) (hdR : PartsDen Cat r.program (Δr.term 𝐊))
    (HD : ValueHyps Cat dimE K wk m leg r) (hnc : NoColourLegs Cat K r) (hrot : RotLaws Cat dimE K)
    (hS : SeamWiresExist Cat r.program cands)
    (hIa : Record.NodeInvDisc Cat K r leg cands ext extMap T code act 𝐈 𝐎 X passes U yT yD Δr a
      (Record.childOff Cat K r i [Step.tens_l] o))
    (hIb : Record.NodeInvDisc Cat K r leg cands ext extMap T code act 𝐈 𝐎 X passes U yT yD Δr b
      (Record.childOff Cat K r i [Step.tens_r] o)) :
    Record.NodeInvDisc Cat K r leg cands ext extMap T code act 𝐈 𝐎 X passes U yT yD Δr i o := by
  obtain ⟨hia, ⟨ca, hca, -⟩⟩ := Record.childAt Cat K r hw he WrapChild.mtensorL
  obtain ⟨hib, ⟨cb, hcb, -⟩⟩ := Record.childAt Cat K r hw he WrapChild.mtensorR
  have hi := (List.getElem?_eq_some_iff.mp he).1
  exact Record.nodeInvDisc_tensor_at (Record.xAt_mtensor hw he) ⟨ca, hca⟩ ⟨cb, hcb⟩ (by omega) (by omega) hact hone
    hσ hvR hdR HD hnc hrot hS (fun _ _ _ _ h => Record.dLink_child_mtensor_exact he h) hIa hIb

/-- **The step of a tensor product of maps at its local tensor in its port, at the disc of the root.** -/
theorem Record.nodeInvPort_mtensor_at {i o a b : ℕ} (hw : WrapNodeAt Cat K r i o)
    (he : r.exprs[i]? = some (.mtensor a b))
    (HD : ValueHyps Cat dimE K wk m leg r) (hnc : NoColourLegs Cat K r) (hrot : RotLaws Cat dimE K)
    (hS : SeamWiresExist Cat r.program cands)
    (hIa : Record.NodeInvPort Cat K r leg cands ext extMap T code act 𝐈 𝐎 X passes U yT yD Δr a
      (Record.childOff Cat K r i [Step.tens_l] o))
    (hIb : Record.NodeInvPort Cat K r leg cands ext extMap T code act 𝐈 𝐎 X passes U yT yD Δr b
      (Record.childOff Cat K r i [Step.tens_r] o)) :
    Record.NodeInvPort Cat K r leg cands ext extMap T code act 𝐈 𝐎 X passes U yT yD Δr i o := by
  obtain ⟨hia, ⟨ca, hca, -⟩⟩ := Record.childAt Cat K r hw he WrapChild.mtensorL
  have hi := (List.getElem?_eq_some_iff.mp he).1
  refine Record.nodeInvPort_mtensor hw he (fun ta hta => ?_) hIa hIb
  rw [(Record.nodeLetters_port HD hnc hrot hS (by omega) hca hta).2.1]

end SymPlGH.Paper.Section14Record
