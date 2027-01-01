module

public import SymPlGH.Paper.DoubleSearch.Gadgets
public import SymPlGH.Paper.DoubleSearch.Kind

/-!
# The double search (Lemma 39.6)

Let `D` be a twinned Hadamard matrix with scalar `1`, given by a code, and let `ℓ` be a period
of a choice for `D`. The double search goes through `N = 1, 2, …` in turn: at the step `N` it
tests the value of the `N`-th connected gadget with two distinct terminals of degree `ℓ`, and
answers *infinite type* if two nonzero entries of the value differ by a number that is not a
root of unity; otherwise it decides the sentence of the `N`-th valid shape of a kind of
certificate, completed, and answers *finite type* if the sentence is true; otherwise it passes
to `N + 1`.

* The kind of certificate, its soundness and the linear test are in
  `SymPlGH.Paper.DoubleSearch.Kind` (`CertificateKind`, `CertificateKind.Sound`,
  `CertificateKind.Sound.frt`).
* `GadgetEnumeration`, `ShapeEnumeration`: enumerations, with gaps allowed (`none`), of exactly
  the connected gadgets with two distinct terminals of degree `ℓ`, and of exactly the valid
  shapes for the input.
* `step`, `doubleSearch`: the step `N` and the search, `some true` meaning finite type and
  `some false` infinite type.
* `doubleSearch_spec`: **Lemma 39.6**: every step is a finite computation (`Computable₂`), the
  double search stops, and its answer is the type of `D`. The proof uses Theorem 7.1 at the
  period `ℓ`, the soundness of the kind, parallel copies (Lemma 2.1), the hypothesis on
  certificates at finite type, the exact arithmetic of Section 40.1 and the decision of
  sentences of Section 45.1 (`decideTokens`).
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Paper.DoubleSearch

open SymPlGH.Decision.Run SymPlGH.Decision.Negative SymPlGH.Decision.RealTest
open SymPlGH.Assembly SymPlGH.FiniteType

/-- **An enumeration of the connected gadgets with two distinct terminals of degree `ℓ`**, gaps
allowed: every entry is such a gadget and every such gadget is an entry. -/
def GadgetEnumeration (ℓ : ℕ) (Ψ : ℕ → Option GadgetCode) : Prop :=
  (∀ N g, Ψ N = some g → g.IsExact ℓ) ∧ ∀ g, g.IsExact ℓ → ∃ N, Ψ N = some g

/-- **An enumeration of the valid shapes of a kind for an input**, gaps allowed. -/
def ShapeEnumeration (K : CertificateKind) (i : K.Input) (Sh : ℕ → Option K.Shape) : Prop :=
  (∀ N s, Sh N = some s → K.valid i s = true) ∧ ∀ s, K.valid i s = true → ∃ N, Sh N = some s

variable (K : CertificateKind) (Ψ : K.Input × ℕ → ℕ → Option GadgetCode)
  (Sh : K.Input → ℕ → Option K.Shape)

/-- **The step `N` of the double search** at an input and a period: `some false` (infinite type)
if the value of the `N`-th gadget fails the test; otherwise `some true` (finite type) if the
sentence of the `N`-th shape, completed, is true; otherwise `none` (pass to `N + 1`). -/
def step (p : K.Input × ℕ) (N : ℕ) : Option Bool :=
  if (Ψ p N).any (nonTorsion (K.code p.1)) then some false
  else if (Sh p.1 N).any (fun s => decideTokens (K.sentence p.1 (K.complete s))) then some true
  else none

/-- **The double search**: the answer of the first step that answers. -/
def doubleSearch (p : K.Input × ℕ) : Part Bool := Nat.rfindOpt (step K Ψ Sh p)

/-- Every step of the double search is a finite computation. -/
theorem step_computable (hΨ : Computable₂ Ψ) (hSh : Computable₂ Sh) :
    Computable₂ (step K Ψ Sh) := by
  have code : Computable fun q : (K.Input × ℕ) × ℕ => K.code q.1.1 :=
    K.code_computable.comp (Computable.fst.comp Computable.fst)
  have t1 : Computable fun q : (K.Input × ℕ) × ℕ => (Ψ q.1 q.2).any (nonTorsion (K.code q.1.1)) :=
    Computable.option_casesOn (hΨ.comp Computable.fst Computable.snd) (Computable.const false)
      (nonTorsion_computable.comp (code.comp Computable.fst) Computable.snd).to₂ |>.of_eq
        fun q => by cases Ψ q.1 q.2 <;> rfl
  have sen : Computable₂ fun (q : (K.Input × ℕ) × ℕ) (s : K.Shape) =>
      decideTokens (K.sentence q.1.1 (K.complete s)) :=
    (decideTokens_computable.comp (K.sentence_computable.comp
      (Computable.fst.comp (Computable.fst.comp Computable.fst))
      (K.complete_computable.comp Computable.snd))).to₂
  have t2 : Computable fun q : (K.Input × ℕ) × ℕ =>
      (Sh q.1.1 q.2).any fun s => decideTokens (K.sentence q.1.1 (K.complete s)) :=
    Computable.option_casesOn (hSh.comp (Computable.fst.comp Computable.fst) Computable.snd)
      (Computable.const false) sen |>.of_eq fun q => by cases Sh q.1.1 q.2 <;> rfl
  refine (Computable.cond t1 (Computable.const (some false))
    (Computable.cond t2 (Computable.const (some true)) (Computable.const none))).of_eq
      fun q => ?_
  simp only [step]
  cases (Ψ q.1 q.2).any (nonTorsion (K.code q.1.1)) <;>
    cases (Sh q.1.1 q.2).any (fun s => decideTokens (K.sentence q.1.1 (K.complete s))) <;> rfl

/-- The double search is a partial computable function of the input and the period. -/
theorem doubleSearch_partrec (hΨ : Computable₂ Ψ) (hSh : Computable₂ Sh) :
    Partrec (doubleSearch K Ψ Sh) :=
  Partrec.rfindOpt (step_computable K Ψ Sh hΨ hSh)

section Answer

variable {K Ψ Sh} {i : K.Input} {ℓ : ℕ} {S : EdgeProblem}

theorem exists_of_any {α : Type} {p : α → Bool} {o : Option α} (h : o.any p = true) :
    ∃ a, o = some a ∧ p a = true := by
  cases o with
  | none => simp at h
  | some a => exact ⟨a, rfl, h⟩

/-- Every answer of a step is the type of the matrix. -/
theorem step_answer (hS : S.HasScalarOne) (hd : Denotes (K.code i) S) (hcase : K.case i)
    (hK : K.Sound) (hΨ : GadgetEnumeration ℓ (Ψ (i, ℓ))) (hSh : ShapeEnumeration K i (Sh i))
    {N : ℕ} {b : Bool} (h : step K Ψ Sh (i, ℓ) N = some b) : (b = true ↔ S.FRT) := by
  unfold step at h
  split_ifs at h with h1 h2
  · cases h
    obtain ⟨g, hg, hn⟩ := exists_of_any h1
    simp only [Bool.false_eq_true, false_iff]
    exact not_frt_of_nonTorsion hd (hΨ.1 N g hg).1 hn
  · cases h
    obtain ⟨s, hs, ht⟩ := exists_of_any h2
    simp only [true_iff]
    exact hK.frt hcase hd hS (hSh.1 N s hs) ((decideTokens_iff _).mp ht)

/-- The double search stops at a step, at the latest at the step of a gadget that fails the
test (infinite type) or of a shape with a true sentence (finite type). -/
theorem exists_step_answer (hd : Denotes (K.code i) S) (hℓ : S.IsPeriod ℓ)
    (hcert : S.FRT → K.HasTrueSentence i) (hΨ : GadgetEnumeration ℓ (Ψ (i, ℓ)))
    (hSh : ShapeEnumeration K i (Sh i)) : ∃ N b, step K Ψ Sh (i, ℓ) N = some b := by
  by_cases hf : S.FRT
  · obtain ⟨s, hs, ht⟩ := hcert hf
    obtain ⟨N, hN⟩ := hSh.2 s hs
    refine ⟨N, ?_⟩
    unfold step
    have h2 : (Sh i N).any (fun s => decideTokens (K.sentence i (K.complete s))) = true := by
      rw [hN]; exact (decideTokens_iff _).mpr ht
    split_ifs with h1
    · exact ⟨false, rfl⟩
    · exact ⟨true, rfl⟩
  · obtain ⟨g, hg, hn⟩ := exists_isExact_nonTorsion hd hℓ hf
    obtain ⟨N, hN⟩ := hΨ.2 g hg
    refine ⟨N, false, ?_⟩
    unfold step
    have h1 : (Ψ (i, ℓ) N).any (nonTorsion (K.code i)) = true := by rw [hN]; exact hn
    simp [h1]

/-- **Lemma 39.6 (the double search).** Let `D` (the edge problem `S`) be a twinned Hadamard
matrix with scalar `1`, given by the code of the input `i` (with candidate data in the
bipartite kind), and let `ℓ` be a period of a choice for `D`. Let a kind of certificate for the
case of `D` be sound, and suppose that, if `D` has finite type, some valid shape of this kind
has, completed, a true sentence. Fix computable enumerations `Ψ` of the connected gadgets of `D`
with two distinct terminals of degree `ℓ` (on the left in the bipartite kind) and `Sh` of the
valid shapes of the kind. Then every step of the double search is a finite computation, the
double search stops at `D`, and its answer is the type of `D`: `true` exactly when `D` has
finite type. -/
theorem doubleSearch_spec (hΨc : Computable₂ Ψ) (hShc : Computable₂ Sh)
    (hS : S.HasScalarOne) (hd : Denotes (K.code i) S) (hℓ : S.IsPeriod ℓ)
    (hcase : K.case i) (hK : K.Sound) (hcert : S.FRT → K.HasTrueSentence i)
    (hΨ : GadgetEnumeration ℓ (Ψ (i, ℓ))) (hSh : ShapeEnumeration K i (Sh i)) :
    Computable₂ (step K Ψ Sh) ∧ (doubleSearch K Ψ Sh (i, ℓ)).Dom ∧
      ∀ b ∈ doubleSearch K Ψ Sh (i, ℓ), (b = true ↔ S.FRT) := by
  refine ⟨step_computable K Ψ Sh hΨc hShc, ?_, fun b hb => ?_⟩
  · obtain ⟨N, b, h⟩ := exists_step_answer hd hℓ hcert hΨ hSh
    exact Nat.rfindOpt_dom.mpr ⟨N, b, h⟩
  · obtain ⟨N, hN⟩ := Nat.rfindOpt_spec hb
    exact step_answer hS hd hcase hK hΨ hSh hN

end Answer

end SymPlGH.Paper.DoubleSearch
