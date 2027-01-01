module

public import SymPlGH.Paper.Section14PlusDiscNodeSimS
public import SymPlGH.Paper.Section14PlusDiscFamilyInsUnit
public import SymPlGH.Paper.Section14PlusDiscRotMoves
public import SymPlGH.Paper.Section14PlusDiscFamilyInsAt

/-!
# A part beside cups placed at the ends of its front (Section 14.10, Lemma 14.47)

A cup placed at an end of the front of a disc makes a new construction (C1) of the cup and the disc: the written-out
part is the disc beside the cup, `c ⊗ (g ⊗ e)` or `g ⊗ (c ⊗ e)` with `c` the cup (after the cups placed in it) and `e`
the identity of the empty string. These parts have no source letters, no variables, no local tensors and output
permutation one (`Blank`), so the simulation of the disc carries over, the places of the target moving past the letters
of the cup on the left (`NodeSimS.wrapLeft`, `NodeSimS.wrapRight`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.Evaluation.Odd.Record
open SymPlGH.Evaluation.Odd.Record.EvenProg (inPC outPC)
open PlanarCounting.Statement (ExactFieldPresentation)

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  {T : LiftedLetters RT R₀.letters H} {d : ℕ} {code : RT.Perms ↪ Fin d} {act : H → RT.Perms → RT.Perms}
  {X : CompressedExpansion R₀.signature} {ws : WordProgram}
  {passes : ℕ → ℕ × Bool → ℕ × Bool → ℕ → Prop} {l l' : H} {c c' : CExpr R₀.signature}
  {lm : ℕ × ℕ → ℕ × ℕ} {U : ℕ × ℕ → Prop}
  {f g' : CExpr R₀.signature} {o o' vb vb' : ℕ} {y y' : List (Fin d)} {σ τ : ℕ → ℕ}

variable (T X ws) in
/-- **A part with no source letters, no variables, no local tensors and output permutation one.** -/
def Blank (x : CExpr R₀.signature) : Prop :=
  inLettersC X ws x = [] ∧ outPC T X ws x = 1 ∧ x.varKinds = [] ∧ Occless x

theorem Blank.tensor {a b : CExpr R₀.signature} (ha : Blank T X ws a) (hb : Blank T X ws b) :
    Blank T X ws (.tensor a b) :=
  ⟨by simp [inLettersC, ha.1, hb.1], by rw [outPC_tensor, ha.2.1, hb.2.1, one_mul],
    by simp [CExpr.varKinds, ha.2.2.1, hb.2.2.1], ⟨ha.2.2.2, hb.2.2.2⟩⟩

theorem Blank.runSrc {a : CExpr R₀.signature} (ha : Blank T X ws a) (o : ℕ) : runSrc ws a o = [] := by
  rw [← List.length_eq_zero_iff, length_runSrc, ← length_inLettersC X, ha.1, List.length_nil]

set_option quotPrecheck false
set_option hygiene false

local notation "𝐒'" => NodeSimS T code act (inPC T X ws) (outPC T X ws) X ws passes lm U c c' y y'

/-- **The part of `cD` replaced by one with the same source letters and agreeing data** (`InsAgree`), every target
letter read through `σ` being read through `τ`. -/
theorem NodeSimS.transfer' {g'' : CExpr R₀.signature} {oD : ℕ}
    (h : 𝐒' σ f g' o o' vb vb' l l')
    (hs : (runSrc ws g' o').map Prod.fst = (runSrc ws g'' oD).map Prod.fst)
    (ht : ∀ k z, ((runTgt ws g' o')[σ k]?).map Prod.fst = some z → ((runTgt ws g'' oD)[τ k]?).map Prod.fst = some z)
    (ha : InsAgree T code act X ws g' g'') : 𝐒' τ f g'' o oD vb vb' l l' where
  src j x hx hu := by
    obtain ⟨z, hz, hw, hm⟩ := h.src j x hx hu
    have hj : j < inLen ws g' := by
      rw [← length_runSrc ws g' o']
      rcases hq : (runSrc ws g' o')[j]? with _ | q
      · rw [hq] at hz; simp at hz
      · exact (List.getElem?_eq_some_iff.mp hq).1
    refine ⟨z, ?_, hw, hm.trans (ha.src l' vb' y' j hj)⟩
    rw [← List.getElem?_map, ← hs, List.getElem?_map]
    exact hz
  tgt k x hx hu := by
    obtain ⟨z, hz, hw⟩ := h.tgt k x hx hu
    exact ⟨z, ht k z hz, hw⟩
  top := by
    have h1 := h.top
    have h2 := ha.top (y'.drop vb') l'
    simp only [nVars] at h2
    rw [h1, h2]
  bands := h.bands
  leaves := h.leaves

private theorem lookup_lt {α : Type} {xs : List α} {i : ℕ} {z : ℕ × ℕ} {fst : α → ℕ × ℕ}
    (h : (xs[i]?).map fst = some z) : i < xs.length := by
  rcases hq : xs[i]? with _ | q
  · rw [hq] at h; simp at h
  · exact (List.getElem?_eq_some_iff.mp hq).1

variable {g e u : CExpr R₀.signature} {oD vbD : ℕ} {lD : H}

/-- **A part with a blank part on its left** (a cup placed at the start of the front): the places of the target move
past the letters of the blank part. -/
theorem NodeSimS.wrapLeft (hact : ∀ t, act t 1 = 1) (hone : ∀ a, act 1 a = a)
    (h : 𝐒' σ f g o (oD + leafCount u) vb vbD l lD) (hu : Blank T X ws u) (he : Blank T X ws e)
    (hτ : ∀ k, σ k < (runTgt ws g (oD + leafCount u)).length → τ k = (runTgt ws u oD).length + σ k) :
    𝐒' τ f (.tensor u (.tensor g e)) o oD vb vbD l lD := by
  refine h.transfer' ?_ ?_ ((InsAgree.unitR hact hone he.1 he.2.1 he.2.2.1 he.2.2.2).trans
    (InsAgree.unitL hact hone hu.1 hu.2.1 hu.2.2.1 hu.2.2.2))
  · simp only [runSrc, hu.runSrc, he.runSrc, List.nil_append, List.append_nil]
  · intro k z hz
    have hk := lookup_lt hz
    rw [hτ k hk, runTgt, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left, runTgt,
      List.getElem?_append_left hk]
    exact hz

/-- **A part with a blank part on its right** (a cup placed at the end of the front): the places of the target stay. -/
theorem NodeSimS.wrapRight (hact : ∀ t, act t 1 = 1) (hone : ∀ a, act 1 a = a)
    (h : 𝐒' σ f g o oD vb vbD l lD) (hu : Blank T X ws u) (he : Blank T X ws e)
    (hτ : ∀ k, σ k < (runTgt ws g oD).length → τ k = σ k) :
    𝐒' τ f (.tensor g (.tensor u e)) o oD vb vbD l lD := by
  have hb := hu.tensor he
  refine h.transfer' ?_ ?_ (InsAgree.unitR hact hone hb.1 hb.2.1 hb.2.2.1 hb.2.2.2)
  · simp only [runSrc, hu.runSrc, he.runSrc, List.append_nil]
  · intro k z hz
    have hk := lookup_lt hz
    rw [hτ k hk, runTgt, List.getElem?_append_left hk]
    exact hz

end SymPlGH.Paper.Section14Record

/-! ## Cups placed at the ends of the front of a disc -/

namespace SymPlGH.Paper.Section14Composite

variable {W A : Type} (K : Kinds W A)

/-- **A disc made of cups**: the bend of a string with cups placed in allowed places of its front. -/
def CupImg (C : Disc W A) : Prop := ∃ (X : List W) (τ : ℕ → ℕ), DiscInsAt K (.bend X) C τ

/-- **A disc with cups placed at the ends of its front** around the disc `G`: each cup makes a construction (C1) of the
disc and the cup (after the cups placed in it), the disc `G` standing at the path `Wp`; `s` moves the places of the front
of `G` to the places of the front of the whole. -/
inductive EndWrap (G : Disc W A) : Disc W A → List Step → (ℕ → ℕ) → Prop
  | refl : EndWrap G G [] id
  | left {F : Disc W A} {Wp : List Step} {s : ℕ → ℕ} (p : List W) (C : Disc W A) :
      EndWrap G F Wp s → CupImg K C →
      EndWrap G (.local p none (.disc C (.disc F .nil))) (Step.tens_r :: Step.tens_l :: Wp)
        (fun j => (C.front K).length + s j)
  | right {F : Disc W A} {Wp : List Step} {s : ℕ → ℕ} (p : List W) (C : Disc W A) :
      EndWrap G F Wp s → CupImg K C →
      EndWrap G (.local p none (.disc F (.disc C .nil))) (Step.tens_l :: Wp) s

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

/-- **The simulation of a disc carries over to the disc with cups placed at the ends of its front**, the places of the
target moved by `s`: the cups are blank parts with as many letters at their targets as in their fronts, and so is the
identity of the empty string. -/
theorem EndWrap.nodeSimS (hact : ∀ t, act t 1 = 1) (hone : ∀ a, act 1 a = a)
    (hcup : ∀ C, CupImg 𝐊 C → Blank T X ws (𝐅 C) ∧ ∀ o', (runTgt ws (𝐅 C) o').length = (C.front 𝐊).length)
    (he : Blank T X ws (flatten Cat ws₀ (.ident [])))
    {G F : Disc Letter (Section14Composite.Piece P)} {Wp : List Step} {s : ℕ → ℕ} (hw : EndWrap 𝐊 G F Wp s) :
    ∀ oF, 𝐒' σ f (𝐅 G) o (compressedBase (𝐅 F) Wp oF) vb vbD l lD → 𝐒' (s ∘ σ) f (𝐅 F) o oF vb vbD l lD := by
  induction hw with
  | refl => intro oF h; simpa [compressedBase] using h
  | @left F Wp s p C _ hC ih =>
      intro oF h
      have h' := ih (oF + leafCount (𝐅 C)) (by simpa [Disc.term, Body.term, flatten, compressedBase] using h)
      have hw := NodeSimS.wrapLeft (u := 𝐅 C) (e := flatten Cat ws₀ (.ident [])) hact hone h' (hcup C hC).1 he
        (τ := fun k => (C.front 𝐊).length + s (σ k)) (fun k _ => by simp [(hcup C hC).2])
      simpa [Disc.term, Body.term, flatten, Function.comp_def] using hw
  | @right F Wp s p C _ hC ih =>
      intro oF h
      have h' := ih oF (by simpa [Disc.term, Body.term, flatten, compressedBase] using h)
      have hw := NodeSimS.wrapRight (u := 𝐅 C) (e := flatten Cat ws₀ (.ident [])) hact hone h' (hcup C hC).1 he
        (τ := s ∘ σ) (fun k _ => rfl)
      simpa [Disc.term, Body.term, flatten] using hw

theorem EndWrap.sub {G F : Disc Letter (Section14Composite.Piece P)} {Wp : List Step} {s : ℕ → ℕ}
    (hw : EndWrap 𝐊 G F Wp s) : compressedSub (𝐅 F) Wp = some (𝐅 G) := by
  induction hw with
  | refl => simp [compressedSub]
  | left p C _ _ ih => simpa [Disc.term, Body.term, flatten, compressedSub] using ih
  | right p C _ _ ih => simpa [Disc.term, Body.term, flatten, compressedSub] using ih

/-- **The place of the inner disc**: the leaf at the path, the same first variable and right lift (the cups around
are blank). -/
theorem EndWrap.posAtL {ρ : H} {c : CExpr P.R.signature}
    (hcupB : ∀ C, CupImg 𝐊 C → Blank T X ws (𝐅 C)) (he : Blank T X ws (flatten Cat ws₀ (.ident [])))
    {G F : Disc Letter (Section14Composite.Piece P)} {Wp : List Step} {s : ℕ → ℕ} (hw : EndWrap 𝐊 G F Wp s) :
    ∀ oF iF vbF lF, PosAtL (outPC T X ws) ρ c (𝐅 F) oF iF vbF lF →
      ∃ iG, PosAtL (outPC T X ws) ρ c (𝐅 G) (compressedBase (𝐅 F) Wp oF) iG vbF lF := by
  induction hw with
  | refl => intro oF iF vbF lF h; exact ⟨iF, by simpa [compressedBase] using h⟩
  | @left F Wp s p C _ hC ih =>
      intro oF iF vbF lF h
      simp only [Disc.term, Body.term, flatten] at h
      have h2 := h.tens_r.tens_l
      have hv : nVars (𝐅 C) = 0 := by simp [nVars, (hcupB C hC).2.2.1]
      have he1 : outPC T X ws (Cat.idPorts ws₀ (Section14Composite.leafPorts Cat ws₀ [])) = 1 := he.2.1
      rw [he1, hv, Nat.add_zero] at h2
      simp only [permLift, inv_one, one_mul] at h2
      obtain ⟨iG, hG⟩ := ih _ _ _ _ h2
      exact ⟨iG, by simpa [Disc.term, Body.term, flatten, compressedBase] using hG⟩
  | @right F Wp s p C _ hC ih =>
      intro oF iF vbF lF h
      simp only [Disc.term, Body.term, flatten] at h
      have h2 := h.tens_l
      have he1 : outPC T X ws (Cat.idPorts ws₀ (Section14Composite.leafPorts Cat ws₀ [])) = 1 := he.2.1
      have hc1 : outPC T X ws (𝐅 C) = 1 := (hcupB C hC).2.1
      rw [outPC_tensor, he1, hc1, one_mul] at h2
      simp only [permLift, inv_one, one_mul] at h2
      obtain ⟨iG, hG⟩ := ih _ _ _ _ h2
      exact ⟨iG, by simpa [Disc.term, Body.term, flatten, compressedBase] using hG⟩

/-- The cups around have no input letters and output permutation one. -/
theorem EndWrap.letters
    (hcupB : ∀ C, CupImg 𝐊 C → Blank T X ws (𝐅 C)) (he : Blank T X ws (flatten Cat ws₀ (.ident [])))
    {G F : Disc Letter (Section14Composite.Piece P)} {Wp : List Step} {s : ℕ → ℕ} (hw : EndWrap 𝐊 G F Wp s) :
    inLettersC X ws (𝐅 F) = inLettersC X ws (𝐅 G) ∧ outPC T X ws (𝐅 F) = outPC T X ws (𝐅 G) := by
  induction hw with
  | refl => exact ⟨rfl, rfl⟩
  | @left F Wp s p C _ hC ih =>
      have hi1 : inLettersC X ws (Cat.idPorts ws₀ (Section14Composite.leafPorts Cat ws₀ [])) = [] := he.1
      have he1 : outPC T X ws (Cat.idPorts ws₀ (Section14Composite.leafPorts Cat ws₀ [])) = 1 := he.2.1
      have hc1 : outPC T X ws (𝐅 C) = 1 := (hcupB C hC).2.1
      have hci : inLettersC X ws (𝐅 C) = [] := (hcupB C hC).1
      simp only [Disc.term, Body.term, flatten]
      refine ⟨?_, ?_⟩
      · simp only [inLettersC] at hci ⊢; rw [hci, hi1, ih.1]; simp
      · simp only [] at hc1; rw [outPC_tensor, outPC_tensor, hc1, he1, ih.2]; simp
  | @right F Wp s p C _ hC ih =>
      have hi1 : inLettersC X ws (Cat.idPorts ws₀ (Section14Composite.leafPorts Cat ws₀ [])) = [] := he.1
      have he1 : outPC T X ws (Cat.idPorts ws₀ (Section14Composite.leafPorts Cat ws₀ [])) = 1 := he.2.1
      have hc1 : outPC T X ws (𝐅 C) = 1 := (hcupB C hC).2.1
      have hci : inLettersC X ws (𝐅 C) = [] := (hcupB C hC).1
      simp only [Disc.term, Body.term, flatten]
      refine ⟨?_, ?_⟩
      · simp only [inLettersC] at hci ⊢; rw [hci, hi1, ih.1]; simp
      · simp only [] at hc1; rw [outPC_tensor, outPC_tensor, hc1, he1, ih.2]; simp

/-- The places of the target compared through a map equal at the places of the target of the expansion. -/
theorem NodeSimS.congr_σ_lt {τ : ℕ → ℕ} {g : CExpr P.R.signature} {oD : ℕ}
    (h : 𝐒' σ f g o oD vb vbD l lD) (he : ∀ k < (runTgt ws f o).length, σ k = τ k) :
    𝐒' τ f g o oD vb vbD l lD :=
  ⟨h.src, fun k x hx hu => by
    rw [← he k (List.getElem?_eq_some_iff.mp hx).1]; exact h.tgt k x hx hu, h.top, h.bands, h.leaves⟩

end Wrap

end SymPlGH.Paper.Section14Record
