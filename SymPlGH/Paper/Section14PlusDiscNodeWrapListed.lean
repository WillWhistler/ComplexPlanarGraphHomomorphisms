module

public import SymPlGH.Paper.Section14PlusDiscCupImgListed
public import SymPlGH.Paper.Section14PlusDiscLetterMove

/-!
# Cups placed at the ends of the front of a disc with listed bends (Section 14.10, Lemma 14.47)

The simulation of a disc carries over to the disc with cups placed at the ends of its front when the bends of the whole
are listed: each cup is then a disc of cups with listed bends, a blank part with as many letters at its target as in
its front.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Composite

section Family
variable {W A : Type} (K : Kinds W A)

mutual
/-- The parts of a disc of the family are parts of the whole. -/
theorem FamDiscAt.parts_mem : ∀ {d : Disc W A} {P : List Step} {d' : Disc W A}, FamDiscAt d P d' →
    ∀ a ∈ (d'.term K).parts, a ∈ (d.term K).parts
  | _, _, _, .self, _, ha => ha
  | _, _, _, .body h, a, ha => by simpa [Disc.term] using FamDiscAtB.parts_mem h a ha
  | _, _, _, .bodyL h, a, ha => by simp [Disc.term, Term.parts, FamDiscAtB.parts_mem h a ha]
  | _, _, _, .wrap h, a, ha => by simp [Disc.term, Term.parts, FamDiscAt.parts_mem h a ha]
  | _, _, _, .pairing h, a, ha => by simp [Disc.term, Term.parts, FamDiscAt.parts_mem h a ha]
  | _, _, _, .bendFront h, a, ha => by simp [Disc.term, Term.parts, FamDiscAt.parts_mem h a ha]

theorem FamDiscAtB.parts_mem : ∀ {b : Body W A} {P : List Step} {d' : Disc W A}, FamDiscAtB b P d' →
    ∀ a ∈ (d'.term K).parts, a ∈ (b.term K).parts
  | _, _, _, .disc h, a, ha => by simp [Body.term, Term.parts, FamDiscAt.parts_mem h a ha]
  | _, _, _, .discR h, a, ha => by simp [Body.term, Term.parts, FamDiscAtB.parts_mem h a ha]
  | _, _, _, .legR h, a, ha => by simp [Body.term, Term.parts, FamDiscAtB.parts_mem h a ha]
end

end Family

end SymPlGH.Paper.Section14Composite

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.Evaluation.Odd.Record SymPlGH.NativeOwner
open SymPlGH.Evaluation.Odd.Record.EvenProg (inPC outPC)
open SymPlGH.Paper.Section14Composite

section Wrap

variable {P : PlusData} {Cat : PlusCatalogue P} {ws₀ : WordProgram}
  {RT : RecordDatum P.L} {H : Type} [Group H] {T : LiftedLetters RT P.R.letters H} {d : ℕ}
  {code : RT.Perms ↪ Fin d} {act : H → RT.Perms → RT.Perms} {X : CompressedExpansion P.R.signature}
  {ws : WordProgram} {passes : ℕ → ℕ × Bool → ℕ × Bool → ℕ → Prop} {lm : ℕ × ℕ → ℕ × ℕ} {U : ℕ × ℕ → Prop}
  {cT cD f : CExpr P.R.signature} {yT yD : List (Fin d)} {σ : ℕ → ℕ} {o vb vbD : ℕ} {l lD : H}

set_option quotPrecheck false
set_option hygiene false

local notation "𝐊" => plusKinds Cat ws₀
local notation "𝐒'" => NodeSimS T code act (inPC T X ws) (outPC T X ws) X ws passes lm U cT cD yT yD
local notation "𝐅" => fun (t : Disc Letter (Section14Composite.Piece P)) => flatten Cat ws₀ (t.term 𝐊)

theorem bendsListed_endL {p : Word} {C F : Disc Letter (Section14Composite.Piece P)}
    (hb : BendsListed Cat ((Disc.local p none (.disc C (.disc F .nil))).term 𝐊)) :
    BendsListed Cat (C.term 𝐊) ∧ BendsListed Cat (F.term 𝐊) :=
  ⟨fun a ha => hb a (by simp [Disc.term, Body.term, Term.parts, ha]),
    fun a ha => hb a (by simp [Disc.term, Body.term, Term.parts, ha])⟩

theorem bendsListed_endR {p : Word} {C F : Disc Letter (Section14Composite.Piece P)}
    (hb : BendsListed Cat ((Disc.local p none (.disc F (.disc C .nil))).term 𝐊)) :
    BendsListed Cat (C.term 𝐊) ∧ BendsListed Cat (F.term 𝐊) :=
  ⟨fun a ha => hb a (by simp [Disc.term, Body.term, Term.parts, ha]),
    fun a ha => hb a (by simp [Disc.term, Body.term, Term.parts, ha])⟩

/-- A disc of the family of a disc with listed bends has listed bends. -/
theorem FamDiscAt.bendsListed {Δ F : Disc Letter (Section14Composite.Piece P)} {Pth : List Step}
    (h : FamDiscAt Δ Pth F) (hb : BendsListed Cat (Δ.term 𝐊)) : BendsListed Cat (F.term 𝐊) :=
  fun a ha => hb a (FamDiscAt.parts_mem 𝐊 h a ha)

/-- The disc inside cups placed at the ends of the front of a disc with listed bends has listed bends. -/
theorem EndWrap.bendsListed_inner {G F : Disc Letter (Section14Composite.Piece P)} {Wp : List Step} {s : ℕ → ℕ}
    (hw : EndWrap 𝐊 G F Wp s) (hb : BendsListed Cat (F.term 𝐊)) : BendsListed Cat (G.term 𝐊) := by
  induction hw with
  | refl => exact hb
  | left p C _ _ ih => exact ih (bendsListed_endL hb).2
  | right p C _ _ ih => exact ih (bendsListed_endR hb).2

/-- **The simulation of a disc carries over to the disc with cups placed at the ends of its front**, the bends of the
whole being listed. -/
theorem EndWrap.nodeSimS_L (hact : ∀ t, act t 1 = 1) (hone : ∀ a, act 1 a = a)
    (hcup : ∀ C, CupImg 𝐊 C → BendsListed Cat (C.term 𝐊) →
      Blank T X ws (𝐅 C) ∧ ∀ o', (runTgt ws (𝐅 C) o').length = (C.front 𝐊).length)
    (he : Blank T X ws (flatten Cat ws₀ (.ident [])))
    {G F : Disc Letter (Section14Composite.Piece P)} {Wp : List Step} {s : ℕ → ℕ} (hw : EndWrap 𝐊 G F Wp s)
    (hb : BendsListed Cat (F.term 𝐊)) :
    ∀ oF, 𝐒' σ f (𝐅 G) o (compressedBase (𝐅 F) Wp oF) vb vbD l lD → 𝐒' (s ∘ σ) f (𝐅 F) o oF vb vbD l lD := by
  induction hw with
  | refl => intro oF h; simpa [compressedBase] using h
  | @left F Wp s p C _ hC ih =>
      intro oF h
      have hc := hcup C hC (bendsListed_endL hb).1
      have h' := ih (bendsListed_endL hb).2 (oF + leafCount (𝐅 C))
        (by simpa [Disc.term, Body.term, flatten, compressedBase] using h)
      have hw := NodeSimS.wrapLeft (u := 𝐅 C) (e := flatten Cat ws₀ (.ident [])) hact hone h' hc.1 he
        (τ := fun k => (C.front 𝐊).length + s (σ k)) (fun k _ => by simp [hc.2])
      simpa [Disc.term, Body.term, flatten, Function.comp_def] using hw
  | @right F Wp s p C _ hC ih =>
      intro oF h
      have hc := hcup C hC (bendsListed_endR hb).1
      have h' := ih (bendsListed_endR hb).2 oF (by simpa [Disc.term, Body.term, flatten, compressedBase] using h)
      have hw := NodeSimS.wrapRight (u := 𝐅 C) (e := flatten Cat ws₀ (.ident [])) hact hone h' hc.1 he
        (τ := s ∘ σ) (fun k _ => rfl)
      simpa [Disc.term, Body.term, flatten] using hw

/-- **The place of the inner disc**, the bends of the whole being listed. -/
theorem EndWrap.posAtL_L {ρ : H} {c : CExpr P.R.signature}
    (hcupB : ∀ C, CupImg 𝐊 C → BendsListed Cat (C.term 𝐊) → Blank T X ws (𝐅 C))
    (he : Blank T X ws (flatten Cat ws₀ (.ident [])))
    {G F : Disc Letter (Section14Composite.Piece P)} {Wp : List Step} {s : ℕ → ℕ} (hw : EndWrap 𝐊 G F Wp s)
    (hb : BendsListed Cat (F.term 𝐊)) :
    ∀ oF iF vbF lF, PosAtL (outPC T X ws) ρ c (𝐅 F) oF iF vbF lF →
      ∃ iG, PosAtL (outPC T X ws) ρ c (𝐅 G) (compressedBase (𝐅 F) Wp oF) iG vbF lF := by
  induction hw with
  | refl => intro oF iF vbF lF h; exact ⟨iF, by simpa [compressedBase] using h⟩
  | @left F Wp s p C _ hC ih =>
      intro oF iF vbF lF h
      have hc := hcupB C hC (bendsListed_endL hb).1
      simp only [Disc.term, Body.term, flatten] at h
      have h2 := h.tens_r.tens_l
      have hv : nVars (𝐅 C) = 0 := by simp [nVars, hc.2.2.1]
      have he1 : outPC T X ws (Cat.idPorts ws₀ (Section14Composite.leafPorts Cat ws₀ [])) = 1 := he.2.1
      rw [he1, hv, Nat.add_zero] at h2
      simp only [permLift, inv_one, one_mul] at h2
      obtain ⟨iG, hG⟩ := ih (bendsListed_endL hb).2 _ _ _ _ h2
      exact ⟨iG, by simpa [Disc.term, Body.term, flatten, compressedBase] using hG⟩
  | @right F Wp s p C _ hC ih =>
      intro oF iF vbF lF h
      have hc := hcupB C hC (bendsListed_endR hb).1
      simp only [Disc.term, Body.term, flatten] at h
      have h2 := h.tens_l
      have he1 : outPC T X ws (Cat.idPorts ws₀ (Section14Composite.leafPorts Cat ws₀ [])) = 1 := he.2.1
      have hc1 : outPC T X ws (𝐅 C) = 1 := hc.2.1
      rw [outPC_tensor, he1, hc1, one_mul] at h2
      simp only [permLift, inv_one, one_mul] at h2
      obtain ⟨iG, hG⟩ := ih (bendsListed_endR hb).2 _ _ _ _ h2
      exact ⟨iG, by simpa [Disc.term, Body.term, flatten, compressedBase] using hG⟩

/-- The cups around have no input letters and output permutation one, the bends of the whole being listed. -/
theorem EndWrap.letters_L
    (hcupB : ∀ C, CupImg 𝐊 C → BendsListed Cat (C.term 𝐊) → Blank T X ws (𝐅 C))
    (he : Blank T X ws (flatten Cat ws₀ (.ident [])))
    {G F : Disc Letter (Section14Composite.Piece P)} {Wp : List Step} {s : ℕ → ℕ} (hw : EndWrap 𝐊 G F Wp s)
    (hb : BendsListed Cat (F.term 𝐊)) :
    inLettersC X ws (𝐅 F) = inLettersC X ws (𝐅 G) ∧ outPC T X ws (𝐅 F) = outPC T X ws (𝐅 G) := by
  induction hw with
  | refl => exact ⟨rfl, rfl⟩
  | @left F Wp s p C _ hC ih =>
      have ih' := ih (bendsListed_endL hb).2
      have hc := hcupB C hC (bendsListed_endL hb).1
      have hi1 : inLettersC X ws (Cat.idPorts ws₀ (Section14Composite.leafPorts Cat ws₀ [])) = [] := he.1
      have he1 : outPC T X ws (Cat.idPorts ws₀ (Section14Composite.leafPorts Cat ws₀ [])) = 1 := he.2.1
      have hc1 : outPC T X ws (𝐅 C) = 1 := hc.2.1
      have hci : inLettersC X ws (𝐅 C) = [] := hc.1
      simp only [Disc.term, Body.term, flatten]
      refine ⟨?_, ?_⟩
      · simp only [inLettersC] at hci ⊢; rw [hci, hi1, ih'.1]; simp
      · simp only [] at hc1; rw [outPC_tensor, outPC_tensor, hc1, he1, ih'.2]; simp
  | @right F Wp s p C _ hC ih =>
      have ih' := ih (bendsListed_endR hb).2
      have hc := hcupB C hC (bendsListed_endR hb).1
      have hi1 : inLettersC X ws (Cat.idPorts ws₀ (Section14Composite.leafPorts Cat ws₀ [])) = [] := he.1
      have he1 : outPC T X ws (Cat.idPorts ws₀ (Section14Composite.leafPorts Cat ws₀ [])) = 1 := he.2.1
      have hc1 : outPC T X ws (𝐅 C) = 1 := hc.2.1
      have hci : inLettersC X ws (𝐅 C) = [] := hc.1
      simp only [Disc.term, Body.term, flatten]
      refine ⟨?_, ?_⟩
      · simp only [inLettersC] at hci ⊢; rw [hci, hi1, ih'.1]; simp
      · simp only [] at hc1; rw [outPC_tensor, outPC_tensor, hc1, he1, ih'.2]; simp

end Wrap

end SymPlGH.Paper.Section14Record
