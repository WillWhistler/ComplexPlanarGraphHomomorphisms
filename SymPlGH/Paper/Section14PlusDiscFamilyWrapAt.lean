module

public import SymPlGH.Paper.Section14PlusDiscNodeWrap
public import SymPlGH.Paper.Section14PlusDiscFamilySurfRun
public import SymPlGH.Paper.Section14PlusDiscFamilyInsSeq

/-! # End cups in the actual flattened disc

The final disc supplies validity and the values of all of its pieces.
Consequently the blank and length conditions for a cup are needed only
at the two children of the frame where it occurs.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.Evaluation.Odd.Record SymPlGH.NativeOwner
open SymPlGH.Evaluation.Odd.Record.EvenProg (inPC outPC)
open SymPlGH.Paper.Section14Composite

theorem occless_of_varKinds_nil {n : ℕ} {S : CouponSignature n} {e : CExpr S}
    (hv : e.varKinds = []) : Occless e := by
  induction e with
  | occ => cases hv
  | comp f g ihf ihg | tensor f g ihf ihg =>
    simp only [CExpr.varKinds, List.append_eq_nil_iff] at hv
    exact ⟨ihf hv.1, ihg hv.2⟩
  | _ => trivial

variable {P : PlusData} {Cat : PlusCatalogue P} {ws₀ : WordProgram}
  {RT : RecordDatum P.L} {H : Type} [Group H] {T : LiftedLetters RT P.R.letters H} {d : ℕ}
  {code : RT.Perms ↪ Fin d} {act : H → RT.Perms → RT.Perms}
  {passes : ℕ → ℕ × Bool → ℕ × Bool → ℕ → Prop} {lm : ℕ × ℕ → ℕ × ℕ} {U : ℕ × ℕ → Prop}
  {cT cD f : CExpr P.R.signature} {yT yD : List (Fin d)} {σ : ℕ → ℕ} {o vb vbD : ℕ} {l lD : H}

set_option quotPrecheck false
set_option hygiene false

local notation "𝐖" => Cat.plusProgram ws₀
local notation "𝐊" => plusKinds Cat ws₀
local notation "𝔻" => Disc Letter (Section14Composite.Piece P)
local notation "𝐒" => NodeSimS T code act (inPC T P.X 𝐖) (outPC T P.X 𝐖) P.X 𝐖 passes lm U cT cD yT yD
local notation "𝐅" δ:arg => flatten Cat ws₀ (Disc.term 𝐊 δ)

theorem blank_emptyId (Cat : PlusCatalogue P) (ws₀ : WordProgram) (T : LiftedLetters RT P.R.letters H) :
    Blank T P.X 𝐖 (flatten Cat ws₀ (.ident [])) := by
  obtain ⟨hi, ho⟩ := ins_id_empty Cat ws₀ T
  obtain ⟨hv, hf, -⟩ := ins_id_plain Cat ws₀ T []
  exact ⟨hi, ho, hv, hf⟩

/-- All later cups preserve the empty input, unit output permutation and
empty variable list of the original cup. -/
theorem cupImg_blank (code : RT.Perms ↪ Fin d)
    (hact : ∀ t, act t 1 = 1) (hone : ∀ a, act 1 a = a)
    (hσ : ∀ a : Letter, T.σ (P.X.letterOf (dualLetter a)) = (T.σ (P.X.letterOf a))⁻¹)
    {C : 𝔻} (hC : CupImg 𝐊 C) (hd : PartsDen Cat ws₀ (C.term 𝐊)) :
    Blank T P.X 𝐖 (𝐅 C) := by
  obtain ⟨X, τ, hi⟩ := hC
  have hb : BendsListed Cat (C.term 𝐊) := BendsListed.of_targets Cat (fun a ha => (hd.1 a ha).2.2)
  have ha := hi.forget.agree (code := code) hact hone hσ hb
  obtain ⟨hI, hO, hV, -⟩ := ins_cup_plain Cat ws₀ T hσ X
  have hv := ha.vars.symm.trans hV
  exact ⟨ha.input.symm.trans hI, ha.output.symm.trans hO, hv, occless_of_varKinds_nil hv⟩

/-- The simulation passes through any history of added end cups in a valid
final disc whose pieces denote their values. -/
theorem EndWrap.nodeSimS_at (hact : ∀ t, act t 1 = 1) (hone : ∀ a, act 1 a = a)
    (hσ : ∀ a : Letter, T.σ (P.X.letterOf (dualLetter a)) = (T.σ (P.X.letterOf a))⁻¹)
    {G F : 𝔻} {Wp : List Step} {s : ℕ → ℕ} (hw : EndWrap 𝐊 G F Wp s)
    (hv : F.Valid 𝐊) (hd : PartsDen Cat ws₀ (F.term 𝐊)) :
    ∀ oF, 𝐒 σ f (𝐅 G) o (compressedBase (𝐅 F) Wp oF) vb vbD l lD →
      𝐒 (s ∘ σ) f (𝐅 F) o oF vb vbD l lD := by
  have he := blank_emptyId Cat ws₀ T
  induction hw with
  | refl => intro oF h; simpa only [compressedBase, Function.id_comp] using h
  | @left F Wp s p C _ hC ih =>
    intro oF h
    have hc : FamDiscAt (.local p none (.disc C (.disc F .nil))) [.tens_l] C := .body (.disc .self)
    have hf : FamDiscAt (.local p none (.disc C (.disc F .nil))) [.tens_r, .tens_l] F :=
      .body (.discR (.disc .self))
    have hu := cupImg_blank code hact hone hσ hC (hc.partsDen hd)
    have h' := ih (hf.valid hv) (hf.partsDen hd) (oF + leafCount (𝐅 C))
      (by simpa only [Disc.term, Body.term, flatten, compressedBase] using h)
    have hw := NodeSimS.wrapLeft hact hone h' hu he
      (τ := fun k => (C.front 𝐊).length + s (σ k)) (fun k _ => by rw [hc.front_length hv hd, Function.comp_apply])
    simpa only [Disc.term, Body.term, flatten, Function.comp_def] using hw
  | @right F Wp s p C _ hC ih =>
    intro oF h
    have hf : FamDiscAt (.local p none (.disc F (.disc C .nil))) [.tens_l] F := .body (.disc .self)
    have hc : FamDiscAt (.local p none (.disc F (.disc C .nil))) [.tens_r, .tens_l] C :=
      .body (.discR (.disc .self))
    have hu := cupImg_blank code hact hone hσ hC (hc.partsDen hd)
    have h' := ih (hf.valid hv) (hf.partsDen hd) oF
      (by simpa only [Disc.term, Body.term, flatten, compressedBase] using h)
    have hw := NodeSimS.wrapRight hact hone h' hu he (τ := s ∘ σ) (fun k _ => rfl)
    simpa only [Disc.term, Body.term, flatten] using hw


end SymPlGH.Paper.Section14Record
