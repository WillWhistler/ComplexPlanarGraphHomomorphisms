module

public import SymPlGH.Paper.Section14PlusDiscNodeStepApply
public import SymPlGH.Paper.Section14PlusDiscLetterMapSimS
public import SymPlGH.Paper.Section14PlusDiscNodeInvRoot

/-!
# The construction (C1) of a node from its disc (Section 14.10, Lemma 14.47)

A segment of a construction (C1) at its place stands in the disc of the root (`Record.dLinkBody_sub`). For a node whose
construction is its disc alone (`.disc Δ .nil`), the simulation of the segment on its own is the simulation of the disc
beside the identity of the empty string (`Record.nodeInvBody_of_disc`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Composite

variable {W A : Type} (K : Kinds W A)

/-- The segment after the discs and legs `Bpre` of a construction (C1). -/
theorem Body.sub_tensRs : ∀ (Bpre R : Body W A),
    ((Bpre.append R).term K).sub (tensRs Bpre.items.length) = some (R.term K)
  | .nil, R => by simp [Body.append, Body.items, tensRs, Term.sub]
  | .disc d r, R => by
      simpa [Body.append, Body.items, tensRs, Body.term, Term.sub] using Body.sub_tensRs r R
  | .leg w r, R => by
      simpa [Body.append, Body.items, tensRs, Body.term, Term.sub] using Body.sub_tensRs r R

end SymPlGH.Paper.Section14Composite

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
local notation "𝐈" => inPC T X (𝐖)
local notation "𝐎" => outPC T X (𝐖)

/-- **A segment at its place stands in the disc of the root**: the written-out segment followed by the rest. -/
theorem Record.dLinkBody_sub {i o : ℕ} {Pth : List Step} {Bimg Bpost : Body Letter (Section14Composite.Piece P)}
    {σ : ℕ → ℕ} {E' : List LetterEntry} (h : Record.DLinkBody Cat K r leg cands ext Δr i o Pth Bimg Bpost σ E') :
    compressedSub (𝐜𝐃) Pth = some (flatten Cat r.program ((Bimg.append Bpost).term 𝐊)) := by
  obtain ⟨-, -, ⟨Pd, q, lam, Bpre, hfam, rfl⟩, -, -⟩ := h
  apply compressedSub_flatten (Cat := Cat) (ws := r.program)
  have hd := FamDiscAt.sub (K := 𝐊) hfam
  cases lam with
  | none =>
      simp only [Option.isSome_none, Bool.false_eq_true, ite_false, List.append_nil]
      rw [Term.sub_append _ _ _ _ hd]
      simpa [Disc.term] using Body.sub_tensRs (𝐊) Bpre (Bimg.append Bpost)
  | some l =>
      simp only [Option.isSome_some, ite_true]
      rw [List.append_assoc, Term.sub_append _ _ _ _ hd]
      simpa [Disc.term, Term.sub] using Body.sub_tensRs (𝐊) Bpre (Bimg.append Bpost)

/-- **The construction (C1) of a node that is its disc alone**: from the invariant of its disc and the places of the
disc of its segments (`hconv`), the invariant of its construction. -/
theorem Record.nodeInvBody_of_disc {i o : ℕ} (hact : ∀ t, act t 1 = 1)
    (he0 : Blank T X (𝐖) (flatten Cat r.program (.ident [])))
    (hconv : ∀ Pth Bimg Bpost σ E', Record.DLinkBody Cat K r leg cands ext Δr i o Pth Bimg Bpost σ E' →
      ∃ (F : Disc Letter (Section14Composite.Piece P)) (E'' : List LetterEntry), Bimg = .disc F .nil ∧
        Record.DLinkDisc Cat K r leg cands ext Δr i o (Pth ++ [Step.tens_l]) F σ E'')
    (hinv : Record.NodeInvDisc Cat K r leg cands ext extMap T code act 𝐈 𝐎 X passes U yT yD Δr i o) :
    Record.NodeInvBody Cat K r leg cands ext extMap T code act 𝐈 𝐎 X passes U yT yD Δr i o := by
  intro iT vbT lT hT Pth Bimg Bpost σ E' hlink iD vbD lD hD hl
  have hsub := Record.dLinkBody_sub hlink
  obtain ⟨F, E'', rfl, hF⟩ := hconv Pth _ Bpost σ E' hlink
  have ht : flatten Cat r.program (((Body.disc F .nil).append Bpost).term 𝐊) =
      .tensor (flatten Cat r.program (F.term 𝐊)) (flatten Cat r.program (Bpost.term 𝐊)) := by
    simp [Body.append, Body.term, flatten]
  rw [ht] at hsub hD
  have hb : compressedBase (𝐜𝐃) (Pth ++ [Step.tens_l]) 0 = compressedBase (𝐜𝐃) Pth 0 := by
    rw [compressedBase_append_of _ _ _ _ _ hsub]; simp [compressedBase]
  have h := hinv _ _ _ hT _ _ _ _ hF _ _ _ (hb ▸ hD.tens_l) hl
  rw [hb] at h
  have hE1 : 𝐎 (flatten Cat r.program (Body.term 𝐊 (.nil : Body Letter (Section14Composite.Piece P)))) = 1 :=
    he0.2.1
  have hEv : nVars (flatten Cat r.program (Body.term 𝐊 (.nil : Body Letter (Section14Composite.Piece P)))) = 0 := by
    have := he0.2.2.1; simp only [nVars]; simp [Body.term] at this ⊢; exact this
  have hEi : inLettersC X (𝐖) (flatten Cat r.program (Body.term 𝐊 (.nil : Body Letter (Section14Composite.Piece P))))
      = [] := he0.1
  have hEf : OccFree (flatten Cat r.program (Body.term 𝐊 (.nil : Body Letter (Section14Composite.Piece P)))) = true :=
    occFree_idPorts Cat r.program _
  refine ⟨NodeSimS.tensorFreeR hact hEf hEv (by rw [hE1]; simpa [permLift] using h.1), ?_, ?_⟩
  · show _ = inLettersC X (𝐖) (flatten Cat r.program (F.term 𝐊)) ++ _
    rw [hEi, List.append_nil]; exact h.2.1
  · show _ = 𝐎 (.tensor (flatten Cat r.program (F.term 𝐊)) _)
    rw [outPC_tensor, hE1, one_mul]; exact h.2.2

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
local notation "𝐈" => inPC T X (𝐖)
local notation "𝐎" => outPC T X (𝐖)

/-- **The invariant of a node whose parts are a disc alone** (`discParts`: no local tensor in its port, its construction
the disc alone), from the invariant of its disc. -/
theorem Record.nodeInv_of_discParts {i o : ℕ} {Δ : Disc Letter (Section14Composite.Piece P)}
    (hP : Record.partsAt' Cat leg cands K r i = discParts Δ) (hact : ∀ t, act t 1 = 1)
    (he0 : Blank T X (𝐖) (flatten Cat r.program (.ident [])))
    (hconv : ∀ Pth Bimg Bpost σ E', Record.DLinkBody Cat K r leg cands ext Δr i o Pth Bimg Bpost σ E' →
      ∃ (F : Disc Letter (Section14Composite.Piece P)) (E'' : List LetterEntry), Bimg = .disc F .nil ∧
        Record.DLinkDisc Cat K r leg cands ext Δr i o (Pth ++ [Step.tens_l]) F σ E'')
    (hinv : Record.NodeInvDisc Cat K r leg cands ext extMap T code act 𝐈 𝐎 X passes U yT yD Δr i o) :
    Record.NodeInv Cat K r leg cands ext extMap T code act 𝐈 𝐎 X passes U yT yD Δr i o := by
  refine ⟨hinv, Record.nodeInvBody_of_disc hact he0 hconv hinv, ?_⟩
  intro _ _ _ _ _ _ hl
  obtain ⟨ht, -⟩ := hl
  rw [hP] at ht
  cases ht

end SymPlGH.Paper.Section14Record
