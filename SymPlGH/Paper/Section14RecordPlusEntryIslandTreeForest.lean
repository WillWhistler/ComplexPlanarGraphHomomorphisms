module

public import SymPlGH.Paper.Section14RecordPlusEntryIslandTreeAssoc

/-!
# Forests in the tree relation (Lemma 14.37, Section 14.10)

The expansion `D⁺` writes a forest `t₁, …, t_k` nested on the left, the equality tensor of three legs followed by the
rest of the forest beside the first tree (`pubForest`); the island core nests the same trees on the right, the last tree
first, by the split of the enlarged COPY (`privForest`, accumulated from the first tree). When every pair of trees
matches, the forests match (`treeMatch_forest`): the accumulated pairs match by the product node, and a bracketing on
the left is passed to one on the right by `treeMatch_reassoc`. The variables of a forest are those of its local tensors
(`varsAcc_dup`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section14Record

open Matrix SymPlGH.Evaluation.Odd.Record
open SymPlGH.Record.Direct (CExpr CompressedExpansion OExpr WordProgram castSource castTarget)
open scoped BigOperators Kronecker

variable {n : ℕ} {S : CouponSignature n}

/-- **A forest nested on the left**: one tree alone, or the equality tensor `dupC` followed by the rest of the forest
beside the first tree. -/
def pubForest (dupC : CExpr S) : CExpr S → List (CExpr S) → CExpr S
  | F, [] => F
  | F, G :: rest => .comp dupC (.tensor (pubForest dupC G rest) F)

/-- **The accumulated forest on the left**: the rest of the forest beside the accumulated tree. -/
def pubAcc (dupC : CExpr S) (Facc : CExpr S) : List (CExpr S) → CExpr S
  | [] => Facc
  | G :: rest => .comp dupC (.tensor (pubForest dupC G rest) Facc)

/-- **The accumulated enlarged forest on the right**: every further tree split off in front of the accumulated one. -/
def privAcc (dp : CExpr S) : CExpr S → List (CExpr S) → CExpr S
  | eacc, [] => eacc
  | eacc, e :: rest => privAcc dp (.comp dp (.tensor e eacc)) rest

section Forest

variable {𝕜 : Type} [CommRing 𝕜] {Λ : Type} [Fintype Λ] [DecidableEq Λ]
  {H : Type} [Group H] {G : Type} [Fintype G] {d : ℕ}
variable {A : RegAlgebra Λ 𝕜} {dim : Fin n → ℕ} {σ : Fin n → H}
  {P : H → ∀ a, RefPassage Λ (Fin (dim a)) 𝕜}
  {mat : ∀ k, Matrix (WordIdx dim (S.output k)) (WordIdx dim (S.input k)) 𝕜}
  {Pi : H → G → Matrix (Λ × Λ) (Λ × Λ) 𝕜} {readers : Fin n → ℕ}
  {Θ : H → ∀ a, Fin (readers a) → Matrix (Λ × WordIdx dim [a]) (Λ × WordIdx dim [a]) 𝕜}
  {code : G ↪ Fin d} {hr : ∀ a, readers a ≤ d}
  {X Xe : CompressedExpansion S} {ws ws' : WordProgram} {fc : Fin S.coupons → Bool} {c₁ : Fin d} {aV a : Fin n}
  {R : ∀ v : List (Fin n), WordIdx dim v → WordIdx dim ([aV] ++ (v ++ [a])) → 𝕜} {cp : Expr S [aV] [a]}

/-- **The variables of the equality tensor followed by two trees side by side** are those of its local tensors. -/
theorem varsAcc_dup {FA FB : CExpr S} (dupC : CExpr S) (Edup : OExpr S [a] [a, a]) (pd : ℕ)
    (hdupX : CExpr.expandVars X ws dupC = some (⟨[a], [a, a], Edup⟩, [pd]))
    (ud : WrapUnit S) (hdupU : wrapUnits dupC = [ud]) (hnd : ud.nVars = 1)
    (hA : VarsAcc X ws a FA) (hB : VarsAcc X ws a FB) : VarsAcc X ws a (.comp dupC (.tensor FA FB)) := by
  intro u v E ps hE
  obtain ⟨u₀, v₀, w₀, e₁, e₂, p₁, p₂, he₁, he₂, hEq, rfl⟩ := expandVars_comp_inv hE
  rw [hdupX] at he₁
  simp only [Option.some.injEq, Prod.mk.injEq] at he₁
  obtain ⟨hs, rfl⟩ := he₁
  cases hs
  cases hEq
  obtain ⟨u₁, v₁, u₂, v₂, EA, EB, pA, pB, ha, hb, hEq₂, rfl⟩ := expandVars_tensor_inv he₂
  obtain ⟨-, hsa⟩ := hA EA pA ha
  obtain ⟨-, hsb⟩ := hB EB pB hb
  refine ⟨rfl, ?_⟩
  have hW : wrapUnits (CExpr.comp dupC (.tensor FA FB)) = [ud] ++ (wrapUnits FA ++ wrapUnits FB) := by
    simp [wrapUnits, hdupU]
  rw [hW]
  simp [hnd, hsa, hsb]
  omega

theorem varsAcc_pubForest (dupC : CExpr S)
    (hvacc : ∀ {FA FB : CExpr S}, VarsAcc X ws a FA → VarsAcc X ws a FB → VarsAcc X ws a (.comp dupC (.tensor FA FB))) :
    ∀ (F : CExpr S) (L : List (CExpr S)), VarsAcc X ws a F → (∀ G ∈ L, VarsAcc X ws a G) →
      VarsAcc X ws a (pubForest dupC F L)
  | F, [], hF, _ => hF
  | F, G :: rest, hF, hL => hvacc (varsAcc_pubForest dupC hvacc G rest (hL G List.mem_cons_self)
      fun G' hG' => hL G' (List.mem_cons_of_mem _ hG')) hF

/-- **Accumulated forests match**: when every pair of trees matches and the product and bracketing steps hold, the
forest nested on the left beside an accumulated tree matches the enlarged forest accumulated on the right. -/
theorem treeMatch_pubAcc (dupC dp : CExpr S)
    (hprod : ∀ {Fa Fb ea eb : CExpr S}, TreeMatch A dim σ P mat Pi readers Θ code hr X Xe ws ws' fc c₁ aV a R cp Fa ea →
      TreeMatch A dim σ P mat Pi readers Θ code hr X Xe ws ws' fc c₁ aV a R cp Fb eb →
      TreeMatch A dim σ P mat Pi readers Θ code hr X Xe ws ws' fc c₁ aV a R cp (.comp dupC (.tensor Fa Fb))
        (.comp dp (.tensor ea eb)))
    (hassoc : ∀ {FA FB FC e : CExpr S}, VarsAcc X ws a FA → VarsAcc X ws a FB → VarsAcc X ws a FC →
      TreeMatch A dim σ P mat Pi readers Θ code hr X Xe ws ws' fc c₁ aV a R cp
        (.comp dupC (.tensor FA (.comp dupC (.tensor FB FC)))) e →
      TreeMatch A dim σ P mat Pi readers Θ code hr X Xe ws ws' fc c₁ aV a R cp
        (.comp dupC (.tensor (.comp dupC (.tensor FA FB)) FC)) e)
    (hvacc : ∀ {FA FB : CExpr S}, VarsAcc X ws a FA → VarsAcc X ws a FB → VarsAcc X ws a (.comp dupC (.tensor FA FB))) :
    ∀ (L : List (CExpr S × CExpr S)) (Facc eacc : CExpr S),
      (∀ p ∈ L, TreeMatch A dim σ P mat Pi readers Θ code hr X Xe ws ws' fc c₁ aV a R cp p.1 p.2 ∧ VarsAcc X ws a p.1) →
      TreeMatch A dim σ P mat Pi readers Θ code hr X Xe ws ws' fc c₁ aV a R cp Facc eacc → VarsAcc X ws a Facc →
      TreeMatch A dim σ P mat Pi readers Θ code hr X Xe ws ws' fc c₁ aV a R cp (pubAcc dupC Facc (L.map Prod.fst))
        (privAcc dp eacc (L.map Prod.snd)) ∧ VarsAcc X ws a (pubAcc dupC Facc (L.map Prod.fst))
  | [], Facc, eacc, _, hT, hV => ⟨hT, hV⟩
  | (Ft, et) :: rest, Facc, eacc, hL, hT, hV => by
      obtain ⟨hTt, hVt⟩ := hL (Ft, et) List.mem_cons_self
      have hL' : ∀ p ∈ rest, _ := fun p hp => hL p (List.mem_cons_of_mem _ hp)
      have ih := treeMatch_pubAcc dupC dp hprod hassoc hvacc rest (.comp dupC (.tensor Ft Facc))
        (.comp dp (.tensor et eacc)) hL' (hprod hTt hT) (hvacc hVt hV)
      simp only [List.map_cons, privAcc]
      cases rest with
      | nil => exact ih
      | cons q rest' =>
          obtain ⟨ihT, ihV⟩ := ih
          simp only [List.map_cons, pubAcc] at ihT ihV ⊢
          have hVr : VarsAcc X ws a (pubForest dupC q.1 (rest'.map Prod.fst)) :=
            varsAcc_pubForest dupC hvacc q.1 _ (hL' q List.mem_cons_self).2 fun G hG => by
              obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hG
              exact (hL' p (List.mem_cons_of_mem _ hp)).2
          refine ⟨?_, ?_⟩
          · show TreeMatch _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
              (.comp dupC (.tensor (pubForest dupC Ft (q.1 :: rest'.map Prod.fst)) Facc)) _
            exact hassoc hVr hVt hV ihT
          · exact hvacc (by simp only [pubForest]; exact hvacc hVr hVt) hV

theorem pubForest_eq_pubAcc (dupC F : CExpr S) : ∀ L : List (CExpr S), pubForest dupC F L = pubAcc dupC F L
  | [] => rfl
  | _ :: _ => rfl

/-- **Forests match**: the forest nested on the left matches the enlarged forest nested on the right, the first tree
innermost, when every pair of trees matches. -/
theorem treeMatch_forest (dupC dp : CExpr S)
    (hprod : ∀ {Fa Fb ea eb : CExpr S}, TreeMatch A dim σ P mat Pi readers Θ code hr X Xe ws ws' fc c₁ aV a R cp Fa ea →
      TreeMatch A dim σ P mat Pi readers Θ code hr X Xe ws ws' fc c₁ aV a R cp Fb eb →
      TreeMatch A dim σ P mat Pi readers Θ code hr X Xe ws ws' fc c₁ aV a R cp (.comp dupC (.tensor Fa Fb))
        (.comp dp (.tensor ea eb)))
    (hassoc : ∀ {FA FB FC e : CExpr S}, VarsAcc X ws a FA → VarsAcc X ws a FB → VarsAcc X ws a FC →
      TreeMatch A dim σ P mat Pi readers Θ code hr X Xe ws ws' fc c₁ aV a R cp
        (.comp dupC (.tensor FA (.comp dupC (.tensor FB FC)))) e →
      TreeMatch A dim σ P mat Pi readers Θ code hr X Xe ws ws' fc c₁ aV a R cp
        (.comp dupC (.tensor (.comp dupC (.tensor FA FB)) FC)) e)
    (hvacc : ∀ {FA FB : CExpr S}, VarsAcc X ws a FA → VarsAcc X ws a FB → VarsAcc X ws a (.comp dupC (.tensor FA FB)))
    (F₁ e₁ : CExpr S) (L : List (CExpr S × CExpr S))
    (h₁ : TreeMatch A dim σ P mat Pi readers Θ code hr X Xe ws ws' fc c₁ aV a R cp F₁ e₁) (hV₁ : VarsAcc X ws a F₁)
    (hL : ∀ p ∈ L, TreeMatch A dim σ P mat Pi readers Θ code hr X Xe ws ws' fc c₁ aV a R cp p.1 p.2 ∧
      VarsAcc X ws a p.1) :
    TreeMatch A dim σ P mat Pi readers Θ code hr X Xe ws ws' fc c₁ aV a R cp (pubForest dupC F₁ (L.map Prod.fst))
      (privAcc dp e₁ (L.map Prod.snd)) := by
  rw [pubForest_eq_pubAcc]
  exact (treeMatch_pubAcc dupC dp hprod hassoc hvacc L F₁ e₁ hL h₁ hV₁).1

end Forest

end SymPlGH.Paper.Section14Record
