module

public import SymPlGH.Paper.Section14PlusDiscEntStepsLight
public import SymPlGH.Paper.Section14PlusDiscNodeChildExact
public import SymPlGH.Paper.Section14PlusDiscNodeStepJuxtBodyAt
public import SymPlGH.Paper.Section14RecordExprsTgtShape

/-!
# The typed letters of the images at the composite kinds of nodes (Section 14.10, Lemma 14.47)

The steps of a scalar times a node, an application, a composite of maps, a juxtaposition and a tensor product of maps,
from the invariants of the earlier nodes, with the places of the children in the disc of the node read off the disc of
the root (`Record.dLink_child_apply_exact`, `Record.dLink_child_mcomp_exact`, `Record.dLink_child_juxt_exact`,
`Record.dLink_child_mtensor_exact`, `Record.dLink_child_juxtBody_exact`, `Record.dLink_child_mtensorBody_exact`). A
composite of maps whose second node is absorbed into the disc of the first asks in addition for the identities of the
second node (`hidB`). A bend never stands at a record without bends.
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

set_option quotPrecheck false
set_option hygiene false

local notation "𝐖" => Cat.plusProgram r.program
local notation "𝐊" => plusKinds Cat r.program
local notation "𝐜𝐃" => flatten Cat r.program (Δr.term (𝐊))
local notation "𝐅" => fun (t : Disc Letter (Section14Composite.Piece P)) => flatten Cat r.program (t.term 𝐊)
local notation "𝐈" => inPC T P.X (𝐖)
local notation "𝐎" => outPC T P.X (𝐖)
local notation "𝐄𝐈" => Record.EntInv Cat K r leg cands ext extMap T 𝐈 𝐎 P.X U Δr

/-- **The step of a scalar times a node.** -/
theorem Record.entInv_scalar_at {i o c a : ℕ} (he : r.exprs[i]? = some (.scalar c a)) (hw : WrapNodeAt Cat K r i o)
    (ih : ∀ a', a' < i → ∀ o', WrapNodeAt Cat K r a' o' → 𝐄𝐈 a' o') : 𝐄𝐈 i o := by
  obtain ⟨ha, hwa⟩ := Record.childAt Cat K r hw he WrapChild.scalar
  exact Record.entInv_scalar he ha (ih a ha _ hwa)

/-- **The disc of a composite construction (C1), at one place**: from the places of the local tensor of the first node
and of the construction of the second. -/
theorem Record.entSim_comp_link (code : RT.Perms ↪ Fin d) {i o m a : ℕ} (hact : ∀ t, act t 1 = 1) (hone : ∀ a, act 1 a = a)
    (hσ : ∀ a : Letter, T.σ (P.X.letterOf (dualLetter a)) = (T.σ (P.X.letterOf a))⁻¹)
    (hdR : PartsDen Cat r.program (Δr.term 𝐊))
    (hx : Record.xAt Cat K r i = .comp (Record.xAt Cat K r a) (Record.xAt Cat K r m))
    {iT vbT : ℕ} {lT : H} (hT : PosAtL 𝐎 1 (Record.plusD Cat K r) (Record.xAt Cat K r i) o iT vbT lT)
    {Pth : List Step} {F : Disc Letter (Section14Composite.Piece P)} (hfam : FamDiscAt Δr Pth F)
    {iD vbD : ℕ} (hD : PosAtL 𝐎 1 (𝐜𝐃) (𝐅 F) (compressedBase (𝐜𝐃) Pth 0) iD vbD lT)
    {G : Disc Letter (Section14Composite.Piece P)} {Wp : List Step} {s σG : ℕ → ℕ}
    {l : Term Letter (Section14Composite.Piece P)} {B : Body Letter (Section14Composite.Piece P)} {Eb : List LetterEntry}
    (hwr : EndWrap 𝐊 G F Wp s) (hG : G = .local (l.src 𝐊) (some l) B)
    (hpa : Record.DLinkPort Cat K r leg cands ext Δr a (Record.childOff Cat K r i [Step.compL] o)
      (Pth ++ Wp ++ [Step.compL]) l)
    (hbm : Record.DLinkBody Cat K r leg cands ext Δr m (Record.childOff Cat K r i [Step.compR] o)
      (Pth ++ Wp ++ [Step.compR]) B .nil σG Eb)
    (hIa : Record.EntInvPort Cat K r leg cands ext extMap T 𝐈 𝐎 P.X U Δr a (Record.childOff Cat K r i [Step.compL] o))
    (hIm : Record.EntInvBody Cat K r leg cands ext extMap T 𝐈 𝐎 P.X U Δr m
      (Record.childOff Cat K r i [Step.compR] o)) :
    Record.EntSim Cat K r leg cands ext extMap T 𝐈 𝐎 P.X U Δr (Record.xAt Cat K r i) o lT := by
  subst hG
  have hdF : PartsDen Cat r.program (F.term 𝐊) := FamDiscAt.partsDen hfam hdR
  have he0 := blank_emptyId Cat r.program T
  have hF := famDiscAt_compressedSub (Cat := Cat) (r := r) hfam
  have hsubG : compressedSub (𝐜𝐃) (Pth ++ Wp) = some (𝐅 (.local (l.src 𝐊) (some l) B)) := by
    rw [compressedSub_append_bind, hF]; exact EndWrap.sub hwr
  have hbaseG : compressedBase (𝐜𝐃) (Pth ++ Wp) 0 =
      compressedBase (𝐅 F) Wp (compressedBase (𝐜𝐃) Pth 0) :=
    compressedBase_append_of _ _ _ _ _ hF
  obtain ⟨iG, hG⟩ := EndWrap.posAtL_at code hact hone hσ hwr hdF _ _ _ _ hD
  rw [← hbaseG] at hG
  have hGt : 𝐅 (.local (l.src 𝐊) (some l) B) = .comp (flatten Cat r.program l) (flatten Cat r.program (B.term 𝐊)) := by
    simp [Disc.term, flatten]
  rw [hGt] at hG hsubG
  have hbL : compressedBase (𝐜𝐃) (Pth ++ Wp ++ [Step.compL]) 0 = compressedBase (𝐜𝐃) (Pth ++ Wp) 0 := by
    rw [compressedBase_append_of _ _ _ _ _ hsubG]; simp [compressedBase]
  have hbR : compressedBase (𝐜𝐃) (Pth ++ Wp ++ [Step.compR]) 0 =
      compressedBase (𝐜𝐃) (Pth ++ Wp) 0 + leafCount (flatten Cat r.program l) := by
    rw [compressedBase_append_of _ _ _ _ _ hsubG]; simp [compressedBase]
  rw [hx] at hT
  have hoL : Record.childOff Cat K r i [Step.compL] o = o := by
    simp [Record.childOff, hx, compressedBase]
  have hoR : Record.childOff Cat K r i [Step.compR] o = o + leafCount (Record.xAt Cat K r a) := by
    simp [Record.childOff, hx, compressedBase]
  have hA := hIa _ _ _ (hoL ▸ hT.compL) _ _ hpa _ _ _ (hbL ▸ hG.compL) rfl
  have hnil : B.append .nil = B := Body.append_nil' B
  have hpost : 𝐎 (flatten Cat r.program (Body.term 𝐊 (.nil : Body Letter (Section14Composite.Piece P)))) = 1 :=
    he0.2.1
  have hM := hIm _ _ _ (hoR ▸ hT.compR) _ _ _ _ _ hbm _ _ _ (by rw [hnil, hbR]; exact hG.compR)
    (by rw [hpost]; simp [permLift])
  rw [hoR] at hM
  rw [hoL] at hA
  rw [hx]
  exact Record.entSim_comp hA hM

/-- **The step of an application at the disc of the root.** -/
theorem Record.entInv_apply_at (code : RT.Perms ↪ Fin d) {i o m a : ℕ} (he : r.exprs[i]? = some (.apply m a)) (hw : WrapNodeAt Cat K r i o)
    (ih : ∀ a', a' < i → ∀ o', WrapNodeAt Cat K r a' o' → 𝐄𝐈 a' o')
    (hact : ∀ t, act t 1 = 1) (hone : ∀ a, act 1 a = a)
    (hσ : ∀ a : Letter, T.σ (P.X.letterOf (dualLetter a)) = (T.σ (P.X.letterOf a))⁻¹)
    (hdR : PartsDen Cat r.program (Δr.term 𝐊)) (hconv : ∀ Pth Bimg Bpost σ E', Record.DLinkBody Cat K r leg cands ext Δr i o Pth Bimg Bpost σ E' →
      ∃ (F : Disc Letter (Section14Composite.Piece P)) (E'' : List LetterEntry), Bimg = .disc F .nil ∧
        Record.DLinkDisc Cat K r leg cands ext Δr i o (Pth ++ [Step.tens_l]) F σ E'') : 𝐄𝐈 i o := by
  obtain ⟨ha, hwa⟩ := Record.childAt Cat K r hw he WrapChild.applyL
  obtain ⟨hm, hwm⟩ := Record.childAt Cat K r hw he WrapChild.applyR
  have hP := Record.partsAt'_apply (Cat := Cat) (leg := leg) (cands := cands) (K := K) he
  rcases compParts_cases (Cat := Cat) (r := r) (Record.envParts' Cat leg cands K r i a)
    (Record.envParts' Cat leg cands K r i m) with h0 | ⟨l, b, -, -, hd⟩
  · exact Record.entInv_of_none (hP.trans h0)
  · refine Record.entInv_of_discParts (hP.trans hd) hconv ?_
    intro iT vbT lT hT Pth F σ E' hlink iD vbD lD hD hl
    subst hl
    obtain ⟨l', b', G, Wp, s, σG, B, Eb, -, -, hwr, hG, -, -, -, hpa, hbm⟩ := Record.dLink_child_apply_exact he hlink
    obtain ⟨Δ, -, hfam, -, -⟩ := hlink
    exact Record.entSim_comp_link code hact hone hσ hdR (Record.xAt_apply hw he).2.2 hT hfam hD hwr hG
      hpa hbm (ih a ha _ hwa).2.2 (ih m hm _ hwm).2.1

/-- **The step of a composite of maps at the disc of the root**: kept as a composite, as an application; kept as the disc
of its first node, from the invariant of the first node at the same disc and the typed letters of the expansion of the
second node at their images there (`hidB`). -/
theorem Record.entInv_mcomp_at (code : RT.Perms ↪ Fin d) {i o a b : ℕ} (he : r.exprs[i]? = some (.mcomp a b)) (hw : WrapNodeAt Cat K r i o)
    (ih : ∀ a', a' < i → ∀ o', WrapNodeAt Cat K r a' o' → 𝐄𝐈 a' o')
    (hact : ∀ t, act t 1 = 1) (hone : ∀ a, act 1 a = a)
    (hσ : ∀ a : Letter, T.σ (P.X.letterOf (dualLetter a)) = (T.σ (P.X.letterOf a))⁻¹)
    (hdR : PartsDen Cat r.program (Δr.term 𝐊)) (hconv : ∀ Pth Bimg Bpost σ E', Record.DLinkBody Cat K r leg cands ext Δr i o Pth Bimg Bpost σ E' →
      ∃ (F : Disc Letter (Section14Composite.Piece P)) (E'' : List LetterEntry), Bimg = .disc F .nil ∧
        Record.DLinkDisc Cat K r leg cands ext Δr i o (Pth ++ [Step.tens_l]) F σ E'')
    (hidB : ∀ iT vbT lT, PosAtL 𝐎 1 (Record.plusD Cat K r) (Record.xAt Cat K r i) o iT vbT lT →
      ∀ Pth F σ E', Record.DLinkDisc Cat K r leg cands ext Δr i o Pth F σ E' →
      ∀ Ea, Record.DLinkDisc Cat K r leg cands ext Δr a (Record.childOff Cat K r i [Step.compL] o) Pth F σ Ea →
      ∀ iD vbD, PosAtL 𝐎 1 (𝐜𝐃) (𝐅 F) (compressedBase (𝐜𝐃) Pth 0) iD vbD lT →
      Record.EntSim Cat K r leg cands ext extMap T 𝐈 𝐎 P.X U Δr (Record.xAt Cat K r b)
        (o + leafCount (Record.xAt Cat K r a)) lT) : 𝐄𝐈 i o := by
  obtain ⟨ha, hwa⟩ := Record.childAt Cat K r hw he WrapChild.mcompL
  obtain ⟨hb, hwb⟩ := Record.childAt Cat K r hw he WrapChild.mcompR
  have hxc := Record.xAt_mcomp hw he
  have hdisc : Record.EntInvDisc Cat K r leg cands ext extMap T 𝐈 𝐎 P.X U Δr i o := by
    intro iT vbT lT hT Pth F σ E' hlink iD vbD lD hD hl
    subst hl
    rcases Record.dLink_child_mcomp_exact he hlink with ⟨Ea, hla⟩ |
      ⟨l', b', G, Wp, s, σG, B, Eb, -, -, hwr, hG, -, -, -, hpa, hbm⟩
    · have hoL : Record.childOff Cat K r i [Step.compL] o = o := by
        simp [Record.childOff, hxc.2.2, compressedBase]
      have hT' := hT
      rw [hxc.2.2] at hT'
      have hA := (ih a ha _ hwa).1 _ _ _ (hoL ▸ hT'.compL) _ _ _ _ hla _ _ _ hD rfl
      rw [hoL] at hA
      rw [hxc.2.2]
      exact Record.entSim_comp hA (hidB _ _ _ hT _ _ _ _ hlink Ea hla _ _ hD)
    · obtain ⟨Δ, -, hfam, -, -⟩ := hlink
      exact Record.entSim_comp_link code hact hone hσ hdR hxc.2.2 hT hfam hD hwr hG hpa hbm
        (ih a ha _ hwa).2.2 (ih b hb _ hwb).2.1
  rcases Record.partsAt'_mcomp (Cat := Cat) (leg := leg) (cands := cands) (K := K) he with
    ⟨Δ, t, -, -, -, hP⟩ | hP
  · exact Record.entInv_of_discParts hP hconv hdisc
  · rcases compParts_cases (Cat := Cat) (r := r) (Record.envParts' Cat leg cands K r i a)
      (Record.envParts' Cat leg cands K r i b) with h0 | ⟨l, bb, -, -, hd⟩
    · exact Record.entInv_of_none (hP.trans h0)
    · exact Record.entInv_of_discParts (hP.trans hd) hconv hdisc

/-- **The step of a juxtaposition at the disc of the root**, from the invariants of the earlier nodes and their
simulations (for the output permutations). -/
theorem Record.entInv_juxt_at (code : RT.Perms ↪ Fin d) {i o a b : ℕ} (he : r.exprs[i]? = some (.juxt a b)) (hw : WrapNodeAt Cat K r i o)
    (ih : ∀ a', a' < i → ∀ o', WrapNodeAt Cat K r a' o' → 𝐄𝐈 a' o')
    (hact : ∀ t, act t 1 = 1) (hone : ∀ a, act 1 a = a)
    (hσ : ∀ a : Letter, T.σ (P.X.letterOf (dualLetter a)) = (T.σ (P.X.letterOf a))⁻¹)
    (hdR : PartsDen Cat r.program (Δr.term 𝐊))
    {dimE : ℕ → ℕ} {wk : ℕ → Word} {m₀ : ℕ} (HD : ValueHyps Cat dimE K wk m₀ leg r) (hnc : NoColourLegs Cat K r)
    (hrot : RotLaws Cat dimE K) (hS : SeamWiresExist Cat r.program cands)
    (hc1 : ∀ i o (Δ : Disc Letter (Section14Composite.Piece P)), Record.partsAt' Cat leg cands K r i = discParts Δ →
      (Record.letterEs' Cat K r leg cands ext i o).2.1 = prefL [Step.tens_l] (Record.letterEs' Cat K r leg cands ext i o).1) :
    𝐄𝐈 i o := by
  obtain ⟨ha, hwa⟩ := Record.childAt Cat K r hw he WrapChild.juxtL
  obtain ⟨hb, hwb⟩ := Record.childAt Cat K r hw he WrapChild.juxtR
  obtain ⟨cb, hcb, -⟩ := id hwb
  have hib : b < r.exprs.length := by have := (List.getElem?_eq_some_iff.mp he).1; omega
  refine ⟨Record.entInvDisc_tensor_at code (Record.xAt_juxt hw he) hact hone hσ hdR
    (fun _ _ _ _ h => Record.dLink_child_juxt_exact he h) (ih a ha _ hwa).1 (ih b hb _ hwb).1
    (fun _ _ _ _ h => (Record.nodeLetters_dLinkDisc (code := code) (hact := hact) (hone := hone) (hσ := hσ) HD hnc hrot hS hdR hib hcb h).2.1),
    Record.entInvBody_tensor (Record.xAt_juxt hw he) (blank_emptyId Cat r.program T) (fun _ _ _ _ _ h => ?_)
      (ih a ha _ hwa).2.1 (ih b hb _ hwb).2.1
      (fun _ _ _ _ _ h => (Record.nodeLetters_dLinkBody (code := code) (hact := hact) (hone := hone) (hσ := hσ) HD hnc hrot hS hdR hib hcb h).2.1), Record.entInvPort_juxt he⟩
  obtain ⟨-, Ba, Bb, σa, σb, Ea, Eb, -, h1, h2, -, h4, h5⟩ := Record.dLink_child_juxtBody_exact Cat K r leg cands ext hc1 he h
  exact ⟨Ba, Bb, σa, σb, Ea, Eb, h1, h2, h4, h5⟩

/-- **The step of a tensor product of maps at the disc of the root**, from the invariants of the earlier nodes and their
simulations (for the output permutations). -/
theorem Record.entInv_mtensor_at (code : RT.Perms ↪ Fin d) {i o a b : ℕ} (he : r.exprs[i]? = some (.mtensor a b)) (hw : WrapNodeAt Cat K r i o)
    (ih : ∀ a', a' < i → ∀ o', WrapNodeAt Cat K r a' o' → 𝐄𝐈 a' o')
    (hact : ∀ t, act t 1 = 1) (hone : ∀ a, act 1 a = a)
    (hσ : ∀ a : Letter, T.σ (P.X.letterOf (dualLetter a)) = (T.σ (P.X.letterOf a))⁻¹)
    (hdR : PartsDen Cat r.program (Δr.term 𝐊))
    {dimE : ℕ → ℕ} {wk : ℕ → Word} {m₀ : ℕ} (HD : ValueHyps Cat dimE K wk m₀ leg r) (hnc : NoColourLegs Cat K r)
    (hrot : RotLaws Cat dimE K) (hS : SeamWiresExist Cat r.program cands)
    (hc1 : ∀ i o (Δ : Disc Letter (Section14Composite.Piece P)), Record.partsAt' Cat leg cands K r i = discParts Δ →
      (Record.letterEs' Cat K r leg cands ext i o).2.1 = prefL [Step.tens_l] (Record.letterEs' Cat K r leg cands ext i o).1) :
    𝐄𝐈 i o := by
  obtain ⟨ha, hwa⟩ := Record.childAt Cat K r hw he WrapChild.mtensorL
  obtain ⟨hb, hwb⟩ := Record.childAt Cat K r hw he WrapChild.mtensorR
  obtain ⟨cb, hcb, -⟩ := id hwb
  have hib : b < r.exprs.length := by have := (List.getElem?_eq_some_iff.mp he).1; omega
  refine ⟨Record.entInvDisc_tensor_at code (Record.xAt_mtensor hw he) hact hone hσ hdR
    (fun _ _ _ _ h => Record.dLink_child_mtensor_exact he h) (ih a ha _ hwa).1 (ih b hb _ hwb).1
    (fun _ _ _ _ h => (Record.nodeLetters_dLinkDisc (code := code) (hact := hact) (hone := hone) (hσ := hσ) HD hnc hrot hS hdR hib hcb h).2.1),
    Record.entInvBody_tensor (Record.xAt_mtensor hw he) (blank_emptyId Cat r.program T) (fun _ _ _ _ _ h => ?_)
      (ih a ha _ hwa).2.1 (ih b hb _ hwb).2.1
      (fun _ _ _ _ _ h => (Record.nodeLetters_dLinkBody (code := code) (hact := hact) (hone := hone) (hσ := hσ) HD hnc hrot hS hdR hib hcb h).2.1),
    Record.entInvPort_mtensor hw he (ih a ha _ hwa).2.2 (ih b hb _ hwb).2.2
      (fun _ _ h => (Record.nodeLetters_dLinkPort HD hnc hrot hS hib hcb h).2.1)⟩
  obtain ⟨-, Ba, Bb, σa, σb, Ea, Eb, -, h1, h2, -, h4, h5⟩ :=
    Record.dLink_child_mtensorBody_exact Cat K r leg cands ext hc1 he h
  exact ⟨Ba, Bb, σa, σb, Ea, Eb, h1, h2, h4, h5⟩

/-- **A bend does not stand at a record whose expressions have no bend.** -/
theorem Record.entInv_bend_noBend {i o a k : ℕ} (hshape : ExprsTgtShape r.exprs) (he : r.exprs[i]? = some (.bend a k)) :
    𝐄𝐈 i o :=
  absurd (List.mem_of_getElem? he) (hshape.noBend a k)

end SymPlGH.Paper.Section14Record
