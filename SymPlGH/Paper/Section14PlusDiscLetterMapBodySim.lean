module

public import SymPlGH.Paper.Section14PlusDiscLetterMapTensorSim
public import SymPlGH.Paper.Section14PlusDiscRotTgt

/-!
# The construction (C1) of a juxtaposition of nodes (Section 14.10, Lemma 14.47)

The construction (C1) of a juxtaposition or of a tensor product of two nodes appends that of the second node to that of
the first (`Body.append`). Its term is the nested tensor product `t₁ ⊗ (t₂ ⊗ ⋯ (tₖ ⊗ T_b))` of the factors `tᵢ` of the
first construction (its discs and the identities of its legs) and of the term `T_b` of the second; the term of the first
alone ends with the identity of the empty string. The expansion `D⁺` has `x_a ⊗ x_b`.

The matching of `x_a ⊗ x_b` with the appended term comes from those of `x_a` and `x_b` with the two terms: the factors of
the first are regrouped into `((t₁ ⊗ t₂) ⊗ ⋯) ⊗ tₖ` by the associativity of the matching on the side of `cD` (taken as the
hypothesis `hassoc`), the identity of the empty string is dropped (`NodeSim.ofTensorFreeR`), and the two arms are joined
(`NodeSim.wireTensor`).

* `rnest`, `lnest`: the right and the left nested tensor products of a list of factors;
* `bodyFactors`: the factors of a construction (C1), with `flatten_body_term` and `flatten_body_append`;
* `NodeSim.rnest_iff`: the regrouping of the factors;
* `NodeSim.juxtBody`: the construction (C1) of a juxtaposition or of a tensor product of two nodes.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

section Nest

variable {n : ℕ} {S : CouponSignature n}

/-- **The right nested tensor product** `t₁ ⊗ (t₂ ⊗ ⋯ (tₖ ⊗ G))` of a list of factors before `G`. -/
def rnest : List (CExpr S) → CExpr S → CExpr S
  | [], G => G
  | t :: ts, G => .tensor t (rnest ts G)

/-- **The left nested tensor product** `((t ⊗ t₁) ⊗ ⋯) ⊗ tₖ` of a first factor and a list of factors. -/
def lnest : CExpr S → List (CExpr S) → CExpr S
  | t, [] => t
  | t, s :: ss => lnest (.tensor t s) ss

end Nest

section Generic

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  {T : LiftedLetters RT R₀.letters H} {d : ℕ} {code : RT.Perms ↪ Fin d} {act : H → RT.Perms → RT.Perms}
  {inProgram outP : CExpr R₀.signature → H} {X : CompressedExpansion R₀.signature} {ws : WordProgram}
  {passes : ℕ → ℕ × Bool → ℕ × Bool → ℕ → Prop} {l l' : H} {c c' : CExpr R₀.signature}
  {lm : ℕ × ℕ → ℕ × ℕ} {U : ℕ × ℕ → Prop}
  {g g' E : CExpr R₀.signature} {o o' vb vb' : ℕ} {y y' : List (Fin d)}

set_option quotPrecheck false
set_option hygiene false

local notation "𝐍" => NodeSim T code act inProgram outP X ws passes lm U c c' y y'

/-- **Dropping a second arm without occurrences, variables and letters on the side of `cD`**: a matching of `g` with
`g' ⊗ E` is a matching of `g` with `g'` at the lift of `g'` past `E` (the converse of `NodeSim.tensorFreeR`). -/
theorem NodeSim.ofTensorFreeR (hact : ∀ t, act t 1 = 1) (hfree : OccFree E = true) (hnv : nVars E = 0)
    (hs : runSrc ws E (o' + leafCount g') = []) (ht : runTgt ws E (o' + leafCount g') = [])
    (hg : 𝐍 g (.tensor g' E) o o' vb vb' l l') :
    𝐍 g g' o o' vb vb' l (permLift (outP E) l') where
  src j x hx hu := by
    obtain ⟨z, hz, hw, hm⟩ := hg.src j x hx hu
    rw [runSrc, hs, List.append_nil] at hz
    have hj : j < (runSrc ws g' o').length := by
      by_contra hn
      rw [List.getElem?_eq_none (by omega)] at hz
      cases hz
    refine ⟨z, hz, hw, ?_⟩
    rw [hm, movesPerm_srcMoves_tensor T code act inProgram outP X ws l' g' E vb' y' j
      (by rwa [length_runSrc] at hj), armMove_occFree T code act inProgram outP X ws hact g' E hfree, mul_one]
  tgt k x hx hu := by
    obtain ⟨z, hz, hw⟩ := hg.tgt k x hx hu
    rw [runTgt, ht, List.append_nil] at hz
    exact ⟨z, hz, hw⟩
  top := by
    have h := hg.top
    have hnv' : (CExpr.varKinds E).length = 0 := hnv
    simp only [topCL, CExpr.varKinds, List.length_append, hnv', Nat.add_zero, List.take_take, min_self,
      topCL_occFree code act inProgram outP hact E hfree, hact, mul_one] at h
    exact h
  bands := hg.bands
  leaves := hg.leaves

variable (hassoc : ∀ (tT A B C : CExpr R₀.signature) (oT oD vbT vbD : ℕ) (lT lD : H),
  𝐍 tT (.tensor (.tensor A B) C) oT oD vbT vbD lT lD ↔ 𝐍 tT (.tensor A (.tensor B C)) oT oD vbT vbD lT lD)
include hassoc

/-- **The regrouping of the factors of a right nested tensor product** `t ⊗ (t₁ ⊗ ⋯ (tₖ ⊗ G))` into
`(((t ⊗ t₁) ⊗ ⋯) ⊗ tₖ) ⊗ G`, on the side of `cD`, by the associativity of the matching. -/
theorem NodeSim.rnest_iff : ∀ (ts : List (CExpr R₀.signature)) (t G tT : CExpr R₀.signature) (oT oD vbT vbD : ℕ)
    (lT lD : H), 𝐍 tT (rnest (t :: ts) G) oT oD vbT vbD lT lD ↔ 𝐍 tT (.tensor (lnest t ts) G) oT oD vbT vbD lT lD
  | [], _, _, _, _, _, _, _, _, _ => Iff.rfl
  | s :: ss, t, G, tT, oT, oD, vbT, vbD, lT, lD => by
      rw [show lnest t (s :: ss) = lnest (.tensor t s) ss from rfl, ← NodeSim.rnest_iff ss (.tensor t s) G tT oT oD vbT vbD lT lD]
      exact (hassoc tT t s (rnest ss G) oT oD vbT vbD lT lD).symm

end Generic

section Plus

open SymPlGH.Paper.Section14Composite

variable {P : PlusData} (Cat : PlusCatalogue P) (ws₀ : WordProgram)

/-- **The factors of a construction (C1)** written out: its discs and the identities of its legs, in their order. -/
def bodyFactors : Body Letter (Section14Composite.Piece P) → List (CExpr P.R.signature)
  | .nil => []
  | .disc d r => flatten Cat ws₀ (Disc.term (plusKinds Cat ws₀) d) :: bodyFactors r
  | .leg w r => Cat.idPorts ws₀ (Section14Composite.leafPorts Cat ws₀ w) :: bodyFactors r

/-- The term of a construction (C1) written out: its factors before the identity of the empty string. -/
theorem flatten_body_term : ∀ b : Body Letter (Section14Composite.Piece P),
    flatten Cat ws₀ (Body.term (plusKinds Cat ws₀) b) = rnest (bodyFactors Cat ws₀ b) (Cat.idPorts ws₀ [])
  | .nil => rfl
  | .disc d r => by
      simp only [Body.term, flatten, bodyFactors, rnest, flatten_body_term r]
  | .leg w r => by
      simp only [Body.term, flatten, bodyFactors, rnest, flatten_body_term r]

/-- The term of an appended construction (C1) written out: the factors of the first before the term of the second. -/
theorem flatten_body_append : ∀ ba bb : Body Letter (Section14Composite.Piece P),
    flatten Cat ws₀ (Body.term (plusKinds Cat ws₀) (ba.append bb)) =
      rnest (bodyFactors Cat ws₀ ba) (flatten Cat ws₀ (Body.term (plusKinds Cat ws₀) bb))
  | .nil, _ => rfl
  | .disc d r, bb => by
      simp only [Body.append, Body.term, flatten, bodyFactors, rnest, flatten_body_append r bb]
  | .leg w r, bb => by
      simp only [Body.append, Body.term, flatten, bodyFactors, rnest, flatten_body_append r bb]

variable {Cat ws₀}
variable {RT : RecordDatum P.L} {H : Type} [Group H]
  {T : LiftedLetters RT P.R.letters H} {d : ℕ} {code : RT.Perms ↪ Fin d} {act : H → RT.Perms → RT.Perms}
  {inProgram outP : CExpr P.R.signature → H} {X : CompressedExpansion P.R.signature}
  {passes : ℕ → ℕ × Bool → ℕ × Bool → ℕ → Prop} {l l' lA : H} {c c' : CExpr P.R.signature}
  {lm : ℕ × ℕ → ℕ × ℕ} {U : ℕ × ℕ → Prop}
  {xa xb : CExpr P.R.signature} {o o' vb vb' : ℕ} {y y' : List (Fin d)}

set_option quotPrecheck false
set_option hygiene false

local notation "𝐖" => Cat.plusProgram ws₀
local notation "𝐍" => NodeSim T code act inProgram outP X 𝐖 passes lm U c c' y y'
local notation "𝐞" => Cat.idPorts ws₀ []

/-- **The construction (C1) of a juxtaposition or of a tensor product of two nodes**: `x_a ⊗ x_b` of `D⁺` matched with
the term of `b_a.append b_b`, from the matching of `x_a` with the term of `b_a` (at a lift `l_A` of the side of `cD`
whose lift past the identity of the empty string is the lift of the first arm) and of `x_b` with the term of `b_b`
standing after the factors `t :: ts` of `b_a`, where `b_a` is not empty; the conditions of `NodeSim.wireTensor` are those
of the regrouped factors `lnest t ts`. -/
theorem NodeSim.juxtBody
    (hassoc : ∀ (tT A B C : CExpr P.R.signature) (oT oD vbT vbD : ℕ) (lT lD : H),
      𝐍 tT (.tensor (.tensor A B) C) oT oD vbT vbD lT lD ↔ 𝐍 tT (.tensor A (.tensor B C)) oT oD vbT vbD lT lD)
    (hact : ∀ t, act t 1 = 1) {ba bb : Body Letter (Section14Composite.Piece P)} {t : CExpr P.R.signature}
    {ts : List (CExpr P.R.signature)} (hf : bodyFactors Cat ws₀ ba = t :: ts)
    (hxa : 𝐍 xa (flatten Cat ws₀ (Body.term (plusKinds Cat ws₀) ba)) o o' vb vb' (permLift (outP xb) l) lA)
    (hlA : permLift (outP 𝐞) lA = permLift (outP (flatten Cat ws₀ (Body.term (plusKinds Cat ws₀) bb))) l')
    (hxb : 𝐍 xb (flatten Cat ws₀ (Body.term (plusKinds Cat ws₀) bb)) (o + leafCount xa)
      (o' + leafCount (lnest t ts)) (vb + nVars xa) (vb' + nVars (lnest t ts)) l l')
    (hletters : inLettersC X 𝐖 xa = inLettersC X 𝐖 (lnest t ts))
    (hout : (outLettersC X 𝐖 xa).length = (outLettersC X 𝐖 (lnest t ts)).length)
    (hlift : permLift (inProgram xa) (permLift (outP xb) l) =
      permLift (inProgram (lnest t ts)) (permLift (outP (flatten Cat ws₀ (Body.term (plusKinds Cat ws₀) bb))) l'))
    (htwist : permTwist (inProgram xa) (outP xa) (permLift (outP xb) l) =
      permTwist (inProgram (lnest t ts)) (outP (lnest t ts))
        (permLift (outP (flatten Cat ws₀ (Body.term (plusKinds Cat ws₀) bb))) l')) :
    𝐍 (.tensor xa xb) (flatten Cat ws₀ (Body.term (plusKinds Cat ws₀) (ba.append bb))) o o' vb vb' l l' := by
  rw [flatten_body_term, hf, NodeSim.rnest_iff hassoc] at hxa
  have hxa' := NodeSim.ofTensorFreeR hact (occFree_idPorts Cat ws₀ []) (by simp [nVars])
    (runSrc_idPorts_nil (Cat := Cat) ws₀ _) (runTgt_idPorts_nil (Cat := Cat) ws₀ _) hxa
  rw [hlA] at hxa'
  rw [flatten_body_append, hf, NodeSim.rnest_iff hassoc]
  exact NodeSim.wireTensor hxa' hxb hletters hout hlift htwist

end Plus

end SymPlGH.Paper.Section14Record
