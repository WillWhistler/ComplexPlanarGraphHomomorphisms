module

public import SymPlGH.Evaluation.Odd.Record.ElemCombR

/-!
# The facts of a join of the comb over a representation

See Section 15.

The fold along the comb over a representation computes the invariant `ElemInvR` at every prefix
(`PhaseComp.elemInvR_combTreeKR`). For the bounds of the values of the comb a join carries more
(`PhaseComp.NodeFactsR`, the counterpart of `PhaseWire.NodeFacts` over a representation): the corner family of the
letter, the linear independence of the family of the join, its members as projected candidates of the prefix and the
letter, its labels as labels of the prefix followed by labels of the letter, the number of its flagged members at most
the square of the size of its family, and its tables with the candidates of the flagged members of the prefix as
candidate keys (`PhaseComp.nodeFactsR_step`, `PhaseComp.nodeFactsR_combTreeKR`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Statement
open RecordDatum JoinAlg JoinCore JoinProg
open scoped BigOperators Kronecker
open CombExt (pfx clsPfx length_pfx getElem_pfx clsPfx_refines)

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}

namespace PhaseComp

variable {V : VerShared R laws} {A : PhaseAction V}

variable {C : PhaseComp A} {ρ : ElemRep A} {Rch : List (Fin V.pieces) → Prop} {Cl : Type} [Fintype Cl]
  [DecidableEq Cl] {d : ℕ}

open VerificationData (length_sel₁_le opSel_length_le)
open VerShared (letterCls letterCls_clsR_clsPfx)
open VerShared (opCoords classAverageOp clsL clsR)

local notation "c₀" => Fintype.card R.Reg

/-- **The facts of a join of the comb over a representation** (the counterpart of `PhaseWire.NodeFacts`): the corner
family of the letter at its corner element, the linear independence of the family of the join, its members as
projected candidates of the families of the prefix and the letter, its labels as labels of the prefix followed by
labels of the letter, at most the square of its size flagged members, and its tables with the candidates of the
flagged members of the prefix as candidate keys. -/
def NodeFactsR (St : ElemStaticR C ρ Rch Cl d) (a : ℕ → Fin V.pieces) (cl : ℕ → Cl) (Dn : ∀ k, C.NMor [] (pfx a k))
    (xs : (b : Fin V.pieces) → ℕ → A.St [b]) (k : ℕ) (v₁ v : NodeVal L.K × CombExt.CombE L.K) : Prop :=
  ∃ ℓ₂ : List (List (ℕ × ℕ)),
    (∀ ℓ ∈ ℓ₂, ℓ.length = (ρ.wm.w [a (k + 1)]).length) ∧
    IsCornerFamily laws (ρ.cor [a (k + 1)] (St.letCor (pfx a (k + 1)) (a (k + 1))))
      (ρ.labelFamily [a (k + 1)] (St.letCor (pfx a (k + 1)) (a (k + 1))) ℓ₂) ∧
    (St.rval (pfx a (k + 1)) (a (k + 1)) (cl (k + 1))).1.2.2 = ℓ₂ ∧
    LinearIndependent L.K (ρ.labelFamily (pfx a (k + 2)) (Dn (k + 2)).1 v.1.2.2) ∧
    (∀ s, ∃ α, ρ.labelFamily (pfx a (k + 2)) (Dn (k + 2)).1 v.1.2.2 s =
      ρ.cor (pfx a (k + 1) ++ [a (k + 1)]) (Dn (k + 2)).1 * ρ.wm.candFam (pfx a (k + 1)) [a (k + 1)]
        (ρ.labelFamily (pfx a (k + 1)) (Dn (k + 1)).1 v₁.1.2.2)
        (ρ.labelFamily [a (k + 1)] (St.letCor (pfx a (k + 1)) (a (k + 1))) ℓ₂) α) ∧
    (∀ ℓ ∈ v.1.2.2, ∃ x ∈ v₁.1.2.2, ∃ y ∈ ℓ₂, ℓ = x ++ y) ∧
    CChain.nAt v.2.2.2 (k + 2) ≤ v.1.2.2.length * v.1.2.2.length ∧
    ∃ n₁ n : ℕ, n₁ = CChain.nAt v₁.2.2.2 (k + 1) ∧ n = CChain.nAt v.2.2.2 (k + 2) ∧
      v.1.1 = semTabC R (ρ.labelFamily (pfx a (k + 2)) (Dn (k + 2)).1 v.1.2.2)
        (CombExt.nodeList ((St.ops (pfx a (k + 2)) (clsPfx cl a (k + 2))).map (mkey R))
          ((CombExt.candList fun (e : Fin n₁) (g : Fin d) =>
            ρ.rep (pfx a (k + 1) ++ [a (k + 1)]) (A.sTen (CChain.zN d (C.elemT a (fun j => (Dn j).1) xs)
              (elemOne a (fun j => (Dn j).1)) v₁.2.2.2 (k + 1) e) (xs (a (k + 1)) g))).map (mkey R))
          (fun a' k' g => hatKey R laws (ρ.wm.w (pfx a (k + 2))) (St.Pi (pfx a (k + 2)) a' k' g))
          (fun (c : Fin n) a' k' g => mkey R (ρ.rep (pfx a (k + 2))
            (CChain.zN d (C.elemT a (fun j => (Dn j).1) xs) (elemOne a (fun j => (Dn j).1)) v.2.2.2
              (k + 2) c)) * hatKey R laws (ρ.wm.w (pfx a (k + 2))) (St.Pi (pfx a (k + 2)) a' k' g)) [])

/-- **The facts of one join of the comb over a representation** (Section 15): from the
invariant of the prefix of length `k + 1`, the join with the letter `a (k + 1)` has the facts `NodeFactsR`. -/
theorem nodeFactsR_step {G : List (Fin V.pieces) → Prop} {letCut : List (Fin V.pieces) → R.Reg → L.K}
    {St : ElemStaticR C ρ Rch Cl d} {a : ℕ → Fin V.pieces} {cl : ℕ → Cl} {Dn : ∀ k, C.NMor [] (pfx a k)}
    {xs : (b : Fin V.pieces) → ℕ → A.St [b]} (Λ : ElemLawsR G letCut St a cl Dn xs) (hd : 0 < d) (k : ℕ)
    (v₁ : NodeVal L.K × CombExt.CombE L.K) (h₁ : ElemInvR G St a cl Dn xs (k + 1) v₁) :
    NodeFactsR St a cl Dn xs k v₁
      (JoinProg.joinValX R.conj c₀ (CombExt.combX (recPres L) R.conj c₀ d V.pieces)
        (St.sch (pfx a (k + 1)) (a (k + 1)) (clsPfx cl a (k + 2)))
        (St.vsch (pfx a (k + 1)) (a (k + 1)) (clsPfx cl a (k + 2)))
        (St.tests (pfx a (k + 1)) (a (k + 1)) (clsPfx cl a (k + 2)))
        (St.gram (pfx a (k + 1)) (a (k + 1)) (clsPfx cl a (k + 2))) v₁
        (St.rval (pfx a (k + 1)) (a (k + 1)) (cl (k + 1)))) := by
  classical
  obtain ⟨hlen₁, -, -, labs₁, Cs₁, n₁, hn₁, hℓ₁, hf₁, hv₁, he₁a, he₁b, he₁c, -⟩ := h₁
  obtain ⟨ℓ₂, n₂, Dr₂, hlen₂, hf₂, hv₂, he₂a, he₂b, he₂c, he₂d⟩ :=
    St.rval_spec (pfx a (k + 1)) (a (k + 1)) (cl (k + 1))
  obtain ⟨ts, gm, hts, hgm, hgram, hW1, hW2⟩ := St.tests_spec (pfx a (k + 1)) (a (k + 1)) (clsPfx cl a (k + 2))
    (Λ.rch (k + 1)) (clsPfx_refines cl a Λ.hcl (k + 2)) (Λ.liveP (k + 2))
  have hsch := St.sch_spec (pfx a (k + 1)) (a (k + 1)) (clsPfx cl a (k + 2)) (cl (k + 1)) (Λ.rch k)
    (letterCls_clsR_clsPfx cl a (k + 1))
  have hvs := St.vsch_spec (pfx a (k + 1)) (a (k + 1)) (clsPfx cl a (k + 2)) (cl (k + 1)) (Λ.rch k)
    (letterCls_clsR_clsPfx cl a (k + 1))
  obtain ⟨y, hy, hjoin⟩ := Λ.juxt k
  -- the keys of the children, on columns, with the passage keys cut at the two ends of the cut
  have hsS := ρ.wm.schemeSplitsC_layouts (pfx a (k + 1)) [a (k + 1)]
    ((St.ops (pfx a (k + 2)) (clsPfx cl a (k + 2))).map (mkey R))
    ((St.ops (pfx a (k + 1)) (clsPfx cl a (k + 1))).map (mkey R)) (Cs₁.map (mkey R)) []
    (fun a' k' g => hatKey R laws (ρ.wm.w (pfx a (k + 1)))
      (St.Pi (pfx a (k + 1)) a' k' g * PhaseWire.colCut R C.comp (ρ.wm.w (pfx a (k + 1)))))
    (fun (c : Fin n₁) a' k' g => mkey R (ρ.rep (pfx a (k + 1))
      (CChain.zN d (C.elemT a (fun j => (Dn j).1) xs) (elemOne a (fun j => (Dn j).1)) v₁.2.2.2
        (k + 1) c)) * hatKey R laws (ρ.wm.w (pfx a (k + 1))) (St.Pi (pfx a (k + 1)) a' k' g))
    (fun s s' => mkey R (R.lineInsert (lineUnit R s s')))
    ((St.rops (pfx a (k + 1)) (a (k + 1)) (cl (k + 1))).map (mkey R))
    (fun g => mkey R (St.Xs (a (k + 1)) g))
    (fun a' k'' k' => hatKey R laws (ρ.wm.w [a (k + 1)])
      (St.Pi [a (k + 1)] a' k'' k' * PhaseWire.colCut R (letCut (pfx a (k + 1))) (ρ.wm.w [a (k + 1)])))
    Dr₂ (St.sch (pfx a (k + 1)) (a (k + 1)) (clsPfx cl a (k + 2))) hsch.1
    (fun s hs e he => by
      rw [List.length_map, List.length_map]
      exact hsch.2 s hs e he)
  have hcut₁ : ∀ j, PhaseWire.colCut R C.comp (ρ.wm.w (pfx a (k + 1))) *
      ρ.labelFamily (pfx a (k + 1)) (Dn (k + 1)).1 labs₁ j = ρ.labelFamily (pfx a (k + 1)) (Dn (k + 1)).1 labs₁ j :=
    fun j => ElemRep.colCut_mul_of_fixed_cor Λ.hρ (Dn (k + 1)) (hf₁.1 j).2
  have hcut₂ : ∀ j, PhaseWire.colCut R (letCut (pfx a (k + 1))) (ρ.wm.w [a (k + 1)]) *
      ρ.labelFamily [a (k + 1)] (St.letCor (pfx a (k + 1)) (a (k + 1))) ℓ₂ j =
        ρ.labelFamily [a (k + 1)] (St.letCor (pfx a (k + 1)) (a (k + 1))) ℓ₂ j := fun j => by
    rw [← (hf₂.1 j).2, ← Matrix.mul_assoc, Λ.letCorCut k]
  have hv₁' : v₁ = ((((semTabC R (ρ.labelFamily (pfx a (k + 1)) (Dn (k + 1)).1 labs₁)
      (CombExt.nodeList ((St.ops (pfx a (k + 1)) (clsPfx cl a (k + 1))).map (mkey R)) (Cs₁.map (mkey R))
        (fun a' k' g => hatKey R laws (ρ.wm.w (pfx a (k + 1)))
          (St.Pi (pfx a (k + 1)) a' k' g * PhaseWire.colCut R C.comp (ρ.wm.w (pfx a (k + 1)))))
        (fun (c : Fin n₁) a' k' g => mkey R (ρ.rep (pfx a (k + 1))
          (CChain.zN d (C.elemT a (fun j => (Dn j).1) xs) (elemOne a (fun j => (Dn j).1)) v₁.2.2.2
            (k + 1) c)) * hatKey R laws (ρ.wm.w (pfx a (k + 1))) (St.Pi (pfx a (k + 1)) a' k' g)) []),
      vTab R (ρ.labelFamily (pfx a (k + 1)) (Dn (k + 1)).1 labs₁) (St.vops (pfx a (k + 1)) (clsPfx cl a (k + 1))),
      labs₁) : NodeVal (recPres L).K), v₁.2) :
        NodeVal (recPres L).K × (CombExt.combX (recPres L) R.conj c₀ d V.pieces).E) := by
    refine Prod.ext (hv₁.trans ?_) rfl
    rw [PhaseWire.semTabC_nodeList_colCut _ _ hcut₁]
  have hv₂' : St.rval (pfx a (k + 1)) (a (k + 1)) (cl (k + 1)) =
      ((((semTabC R (ρ.labelFamily [a (k + 1)] (St.letCor (pfx a (k + 1)) (a (k + 1))) ℓ₂)
        (CombExt.letterOps (fun s s' => mkey R (R.lineInsert (lineUnit R s s')))
          ((St.rops (pfx a (k + 1)) (a (k + 1)) (cl (k + 1))).map (mkey R))
          (fun g => mkey R (St.Xs (a (k + 1)) g))
          (fun a' k'' k' => hatKey R laws (ρ.wm.w [a (k + 1)])
            (St.Pi [a (k + 1)] a' k'' k' * PhaseWire.colCut R (letCut (pfx a (k + 1))) (ρ.wm.w [a (k + 1)])))
          Dr₂),
        vTab R (ρ.labelFamily [a (k + 1)] (St.letCor (pfx a (k + 1)) (a (k + 1))) ℓ₂)
          (St.rvops (pfx a (k + 1)) (a (k + 1)) (cl (k + 1))), ℓ₂) : NodeVal (recPres L).K),
        (St.rval (pfx a (k + 1)) (a (k + 1)) (cl (k + 1))).2) :
          NodeVal (recPres L).K × (CombExt.combX (recPres L) R.conj c₀ d V.pieces).E) := by
    refine Prod.ext (hv₂.trans ?_) rfl
    rw [PhaseWire.semTabC_letterOps_colCut _ _ hcut₂]
  have hDD : wordProd (Dn (k + 2)) (Dn (k + 2)) = Dn (k + 2) :=
    wordProd_corner_self (Λ.liveP (k + 2)) (clsPfx cl a (k + 2)) (clsPfx_refines cl a Λ.hcl (k + 2)) (Dn (k + 2))
      (Λ.hD (k + 2))
  have h𝔇 := ElemRep.rep_corner_adj Λ.hρ (clsPfx cl a (k + 2)) (clsPfx_refines cl a Λ.hcl (k + 2)) (Dn (k + 2))
    (Λ.hD (k + 2))
  obtain ⟨labs, hlen, hfam, heq, hli, hrep, hcat⟩ := ElemRep.combNode_evalC Λ.hA Λ.hρ (pfx a (k + 1)) (a (k + 1))
    (clsPfx cl a (k + 2)) (clsPfx_refines cl a Λ.hcl (k + 2)) (Λ.liveP (k + 2)) (Dn (k + 2)) (Λ.hD (k + 2))
    y hy (Dn (k + 1)).1 (St.letCor (pfx a (k + 1)) (a (k + 1))) hjoin labs₁ ℓ₂ hℓ₁ hlen₂ hf₁ hf₂
    ((St.ops (pfx a (k + 1)) (clsPfx cl a (k + 1))).map (mkey R)) (Cs₁.map (mkey R)) []
    (fun a' k' g => hatKey R laws (ρ.wm.w (pfx a (k + 1)))
      (St.Pi (pfx a (k + 1)) a' k' g * PhaseWire.colCut R C.comp (ρ.wm.w (pfx a (k + 1)))))
    (fun (c : Fin n₁) a' k' g => mkey R (ρ.rep (pfx a (k + 1))
      (CChain.zN d (C.elemT a (fun j => (Dn j).1) xs) (elemOne a (fun j => (Dn j).1)) v₁.2.2.2
        (k + 1) c)) * hatKey R laws (ρ.wm.w (pfx a (k + 1))) (St.Pi (pfx a (k + 1)) a' k' g))
    ((St.rops (pfx a (k + 1)) (a (k + 1)) (cl (k + 1))).map (mkey R))
    (fun g => mkey R (St.Xs (a (k + 1)) g))
    (fun a' k'' k' => hatKey R laws (ρ.wm.w [a (k + 1)])
      (St.Pi [a (k + 1)] a' k'' k' * PhaseWire.colCut R (letCut (pfx a (k + 1))) (ρ.wm.w [a (k + 1)])))
    Dr₂ v₁.2 (St.rval (pfx a (k + 1)) (a (k + 1)) (cl (k + 1))).2
    ⟨by rw [List.length_map]; exact he₁a, by rw [List.length_map]; exact he₁b, he₁c⟩
    ⟨by rw [List.length_map]; exact he₂a, he₂b, he₂c, he₂d⟩
    (St.ops (pfx a (k + 2)) (clsPfx cl a (k + 2))) (St.sch (pfx a (k + 1)) (a (k + 1)) (clsPfx cl a (k + 2))) hsS
    (St.vops (pfx a (k + 2)) (clsPfx cl a (k + 2))) (St.vops (pfx a (k + 1)) (clsPfx cl a (k + 1)))
    (St.rvops (pfx a (k + 1)) (a (k + 1)) (cl (k + 1)))
    (St.vsch (pfx a (k + 1)) (a (k + 1)) (clsPfx cl a (k + 2))) hvs ts gm hgram hW1 hW2
    (fun (e : Fin n₁) (g : Fin d) => ρ.rep (pfx a (k + 1) ++ [a (k + 1)]) (A.sTen
      (CChain.zN d (C.elemT a (fun j => (Dn j).1) xs) (elemOne a (fun j => (Dn j).1)) v₁.2.2.2
        (k + 1) e) (xs (a (k + 1)) g)))
    (fun a' k'' k₀ => hatKey R laws (ρ.wm.w (pfx a (k + 1) ++ [a (k + 1)]))
      (St.Pi (pfx a (k + 1) ++ [a (k + 1)]) a' k'' k₀ *
        PhaseWire.colCut R C.comp (ρ.wm.w (pfx a (k + 1) ++ [a (k + 1)]))))
    (fun e g X₁ X₂ h1 h2 => Λ.split k _ g (isOE_zN_nmor Λ.hA Dn Λ.isOE_xs v₁.2.2.2 (k + 1) e).1
      (isOE_zN_nmor Λ.hA Dn Λ.isOE_xs v₁.2.2.2 (k + 1) e).2 X₁ X₂ h1 h2)
    (fun a' k'' k₀ X₁ X₂ h1 h2 => by
      simp only [hatKey_apply, Matrix.mul_assoc]
      exact Λ.receiver k a' k'' k₀ X₁ X₂ h1 h2)
    (fun e g v hv => Λ.hρ.rightLin _ _ (PhaseAction.isOE_sTen Λ.hA
      (isOE_zN_nmor Λ.hA Dn Λ.isOE_xs v₁.2.2.2 (k + 1) e).1 (Λ.isOE_xs _ _)) v hv)
    (ρ.cor (pfx a (k + 1) ++ [a (k + 1)]) (Dn (k + 2)).1) rfl
    (fun a' k' k₀ v hv hfix => by
      have hc : PhaseWire.colCut R C.comp (ρ.wm.w (pfx a (k + 1) ++ [a (k + 1)])) * v = v :=
        ElemRep.colCut_mul_of_fixed_cor Λ.hρ (Dn (k + 2)) hfix
      simp only [hatKey_apply, Matrix.mul_assoc, hc]
      exact ⟨rightLinVec_renew laws _ _, Λ.corner (k + 2) a' k' k₀ v hv hfix⟩)
    (ρ.rep (pfx a (k + 1) ++ [a (k + 1)]) (Dn (k + 2)).1) h𝔇
    (fun v _ hv => ((ElemRep.cor_fixed_iff_both Λ.hA Λ.hρ (Dn (k + 2)) hDD v).mp hv).1)
    (fun v hv => ElemRep.rightLinVec_rep_nmor Λ.hA Λ.hρ (Dn (k + 2)) hv)
    (fun e g v _ hfix => ElemRep.cor_rep_mul_fixed Λ.hA Λ.hρ (Dn (k + 2)) hDD (PhaseAction.isOE_sTen Λ.hA
      (isOE_zN_nmor Λ.hA Dn Λ.isOE_xs v₁.2.2.2 (k + 1) e).1 (Λ.isOE_xs _ _)) hfix)
  have hfW : ∀ i, ρ.rep (pfx a (k + 1) ++ [a (k + 1)]) (Dn (k + 2)).1 *
      ρ.labelFamily (pfx a (k + 1) ++ [a (k + 1)]) (Dn (k + 2)).1 labs i =
        ρ.labelFamily (pfx a (k + 1) ++ [a (k + 1)]) (Dn (k + 2)).1 labs i :=
    fun i => ((ElemRep.cor_fixed_iff_both Λ.hA Λ.hρ (Dn (k + 2)) hDD _).mp (hfam.1 i).2).1
  have hcutN : ∀ j, PhaseWire.colCut R C.comp (ρ.wm.w (pfx a (k + 1) ++ [a (k + 1)])) *
      ρ.labelFamily (pfx a (k + 1) ++ [a (k + 1)]) (Dn (k + 2)).1 labs j =
        ρ.labelFamily (pfx a (k + 1) ++ [a (k + 1)]) (Dn (k + 2)).1 labs j :=
    fun j => ElemRep.colCut_mul_of_fixed_cor Λ.hρ (Dn (k + 2)) (hfam.1 j).2
  -- the operators of the join: the identity, then the projected candidates
  have hops : ∀ o, 0 < o → o < (1 :: CombExt.candList fun (e : Fin n₁) (g : Fin d) =>
      ρ.rep (pfx a (k + 1) ++ [a (k + 1)]) (Dn (k + 2)).1 * ρ.rep (pfx a (k + 1) ++ [a (k + 1)]) (A.sTen
        (CChain.zN d (C.elemT a (fun j => (Dn j).1) xs) (elemOne a (fun j => (Dn j).1)) v₁.2.2.2
          (k + 1) e) (xs (a (k + 1)) g)) * ρ.rep (pfx a (k + 1) ++ [a (k + 1)]) (Dn (k + 2)).1).length →
      (1 :: CombExt.candList fun (e : Fin n₁) (g : Fin d) =>
        ρ.rep (pfx a (k + 1) ++ [a (k + 1)]) (Dn (k + 2)).1 * ρ.rep (pfx a (k + 1) ++ [a (k + 1)]) (A.sTen
          (CChain.zN d (C.elemT a (fun j => (Dn j).1) xs) (elemOne a (fun j => (Dn j).1)) v₁.2.2.2
            (k + 1) e) (xs (a (k + 1)) g)) * ρ.rep (pfx a (k + 1) ++ [a (k + 1)]) (Dn (k + 2)).1).getD o 0 =
      ρ.rep (pfx a (k + 1 + 1)) (C.elemT a (fun j => (Dn j).1) xs (k + 1) ((o - 1) % d)
        (CChain.zN d (C.elemT a (fun j => (Dn j).1) xs) (elemOne a (fun j => (Dn j).1)) v₁.2.2.2
          (k + 1) ((o - 1) / d))) := by
    intro o ho hlt
    rw [List.length_cons, CombExt.length_candList] at hlt
    obtain ⟨o', rfl⟩ : ∃ o', o = o' + 1 := ⟨o - 1, by omega⟩
    rw [List.getD_cons_succ, Nat.add_sub_cancel]
    have he : o' / d < n₁ := by
      rw [Nat.div_lt_iff_lt_mul hd]
      omega
    have hg : o' % d < d := Nat.mod_lt _ hd
    have ho' : o' = ((⟨o' / d, he⟩ : Fin n₁) : ℕ) * d + ((⟨o' % d, hg⟩ : Fin d) : ℕ) := by
      show o' = o' / d * d + o' % d
      rw [Nat.mul_comm]
      exact (Nat.div_add_mod o' d).symm
    conv_lhs => rw [ho']
    rw [getD_candList]
    exact (Λ.proj (k + 1) (o' % d) _ (isOE_zN_nmor Λ.hA Dn Λ.isOE_xs v₁.2.2.2 (k + 1) (o' / d)).1).symm
  have hcm := CombExt.candList_map (fun (e : Fin n₁) (g : Fin d) =>
    ρ.rep (pfx a (k + 1) ++ [a (k + 1)]) (A.sTen
      (CChain.zN d (C.elemT a (fun j => (Dn j).1) xs) (elemOne a (fun j => (Dn j).1)) v₁.2.2.2
        (k + 1) e) (xs (a (k + 1)) g))) (mkey R)  -- the facts of the family of the join
  have hlabsv : (JoinProg.joinValX R.conj c₀ (CombExt.combX (recPres L) R.conj c₀ d V.pieces)
      (St.sch (pfx a (k + 1)) (a (k + 1)) (clsPfx cl a (k + 2)))
      (St.vsch (pfx a (k + 1)) (a (k + 1)) (clsPfx cl a (k + 2)))
      (St.tests (pfx a (k + 1)) (a (k + 1)) (clsPfx cl a (k + 2)))
      (St.gram (pfx a (k + 1)) (a (k + 1)) (clsPfx cl a (k + 2))) v₁
      (St.rval (pfx a (k + 1)) (a (k + 1)) (cl (k + 1)))).1.2.2 = labs := by
    rw [hv₁', hv₂', ← hts, ← hgm]
    exact congrArg (fun x => x.1.2.2) heq
  have hl₁ : v₁.1.2.2 = labs₁ := congrArg (fun x => x.2.2) hv₁
  have hl₂ : (St.rval (pfx a (k + 1)) (a (k + 1)) (cl (k + 1))).1.2.2 = ℓ₂ := congrArg (fun x => x.2.2) hv₂
  refine ⟨ℓ₂, hlen₂, hf₂, hl₂, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hlabsv]
    exact hli
  · rw [hlabsv, hl₁]
    exact hrep
  · rw [hlabsv, hl₁]
    exact hcat
  · -- the members flagged at the join: the flagged operators of the projected candidates on the family of the node
    have hB : ∀ X ∈ (1 :: CombExt.candList fun (e : Fin n₁) (g : Fin d) =>
        ρ.rep (pfx a (k + 1) ++ [a (k + 1)]) (Dn (k + 2)).1 *
        ρ.rep (pfx a (k + 1) ++ [a (k + 1)]) (A.sTen
          (CChain.zN d (C.elemT a (fun j => (Dn j).1) xs) (elemOne a (fun j => (Dn j).1)) v₁.2.2.2
            (k + 1) e) (xs (a (k + 1)) g)) * ρ.rep (pfx a (k + 1) ++ [a (k + 1)]) (Dn (k + 2)).1),
        ∀ v ∈ Submodule.span L.K (Set.range (ρ.labelFamily (pfx a (k + 1) ++ [a (k + 1)]) (Dn (k + 2)).1 labs)),
          X * v ∈ Submodule.span L.K
            (Set.range (ρ.labelFamily (pfx a (k + 1) ++ [a (k + 1)]) (Dn (k + 2)).1 labs)) := by
      intro X hX v hv
      obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun L.K).mp hv
      rw [Matrix.mul_sum]
      refine Submodule.sum_mem _ fun i _ => ?_
      rw [Matrix.mul_smul]
      refine Submodule.smul_mem _ _ ?_
      rcases List.mem_cons.mp hX with rfl | hX
      · rw [Matrix.one_mul]
        exact Submodule.subset_span ⟨i, rfl⟩
      · unfold CombExt.candList at hX
        obtain ⟨e, -, hX⟩ := List.mem_flatMap.mp hX
        obtain ⟨g, -, rfl⟩ := List.mem_map.mp hX
        have hOE : A.IsOE (pfx a (k + 1) ++ [a (k + 1)]) (A.sTen (CChain.zN d (C.elemT a (fun j => (Dn j).1) xs)
            (elemOne a (fun j => (Dn j).1)) v₁.2.2.2 (k + 1) e) (xs (a (k + 1)) g)) :=
          PhaseAction.isOE_sTen Λ.hA (isOE_zN_nmor Λ.hA Dn Λ.isOE_xs v₁.2.2.2 (k + 1) e).1 (Λ.isOE_xs (a (k + 1)) g)
        rw [Matrix.mul_assoc, hfW i, Matrix.mul_assoc,
          ← ElemRep.cor_rep_mul_fixed (U := pfx a (k + 1) ++ [a (k + 1)]) Λ.hA Λ.hρ (Dn (k + 2)) hDD hOE
            (hfam.1 i).2]
        exact hfam.2 _ (ElemRep.rightLinVec_rep_nmor (U := pfx a (k + 1) ++ [a (k + 1)]) Λ.hA Λ.hρ (Dn (k + 2))
          (Λ.hρ.rightLin _ _ hOE _ (hfam.1 i).1))
    rw [hlabsv, hv₁', hv₂', ← hts, ← hgm]
    refine (congrArg (fun x : NodeVal (recPres L).K × (CombExt.combX (recPres L) R.conj c₀ d V.pieces).E =>
      CChain.nAt x.2.2.2 (k + 2) ≤ labs.length * labs.length) heq).mpr ?_
    dsimp only
    rw [CChain.nAt, List.getD_append_right _ _ _ _ (by omega), hlen₁, Nat.sub_self, List.getD_cons_zero,
      List.length_map]
    exact (opSel_length_le laws _ _ hB).trans (Nat.mul_le_mul (length_sel₁_le _) (length_sel₁_le _))
  · -- the tables of the join, with the candidates of the flagged members of the prefix as candidate keys
    rw [hv₁', hv₂', ← hts, ← hgm]
    refine (congrArg (fun x : NodeVal (recPres L).K × (CombExt.combX (recPres L) R.conj c₀ d V.pieces).E =>
      ∃ n₁' n : ℕ, n₁' = CChain.nAt v₁.2.2.2 (k + 1) ∧ n = CChain.nAt x.2.2.2 (k + 2) ∧
        x.1.1 = semTabC R (ρ.labelFamily (pfx a (k + 2)) (Dn (k + 2)).1 x.1.2.2)
          (CombExt.nodeList ((St.ops (pfx a (k + 2)) (clsPfx cl a (k + 2))).map (mkey R))
            ((CombExt.candList fun (e : Fin n₁') (g : Fin d) =>
              ρ.rep (pfx a (k + 1) ++ [a (k + 1)]) (A.sTen (CChain.zN d (C.elemT a (fun j => (Dn j).1) xs)
                (elemOne a (fun j => (Dn j).1)) v₁.2.2.2 (k + 1) e) (xs (a (k + 1)) g))).map (mkey R))
            (fun a' k' g => hatKey R laws (ρ.wm.w (pfx a (k + 2))) (St.Pi (pfx a (k + 2)) a' k' g))
            (fun (c : Fin n) a' k' g => mkey R (ρ.rep (pfx a (k + 2))
              (CChain.zN d (C.elemT a (fun j => (Dn j).1) xs) (elemOne a (fun j => (Dn j).1)) x.2.2.2
                (k + 2) c)) * hatKey R laws (ρ.wm.w (pfx a (k + 2))) (St.Pi (pfx a (k + 2)) a' k' g)) []))
      heq).mpr ?_
    refine ⟨n₁, ?_, hn₁, ?_, ?_⟩
    rotate_left 2
    · dsimp only
      rw [← hcm]
      refine Eq.trans (PhaseWire.semTabC_nodeList_colCut₂ _ C.comp hcutN _ _ _ _ _) ?_
      exact semTabC_nodeList_congr _ _ _ _ _ _ _ fun c a' k' g =>
        ElemRep.blocksOf_derivedC ρ C a (fun j => (Dn j).1) xs d (k + 1) v₁.2.2.2 hlen₁ _ h𝔇 hfW _
          List.getD_cons_zero hops _ c _
    · dsimp only
      rw [CChain.nAt, List.getD_append_right _ _ _ _ (by omega), hlen₁, Nat.sub_self, List.getD_cons_zero,
        List.length_map]
      rfl

/-- **The facts of the joins of the comb over a representation**: at every join of the comb the facts `NodeFactsR`
hold between the values of the comb over the prefixes of lengths `k + 1` and `k + 2`. -/
theorem nodeFactsR_combTreeKR {G : List (Fin V.pieces) → Prop} {letCut : List (Fin V.pieces) → R.Reg → L.K}
    {St : ElemStaticR C ρ Rch Cl d} {a : ℕ → Fin V.pieces} {cl : ℕ → Cl} {Dn : ∀ k, C.NMor [] (pfx a k)}
    {xs : (b : Fin V.pieces) → ℕ → A.St [b]} (Λ : ElemLawsR G letCut St a cl Dn xs) (hd : 0 < d) (k : ℕ) :
    NodeFactsR St a cl Dn xs k
      ((combTreeKR St a cl (k + 1)).eval R.conj c₀ (CombExt.combX (recPres L) R.conj c₀ d V.pieces))
      ((combTreeKR St a cl (k + 2)).eval R.conj c₀ (CombExt.combX (recPres L) R.conj c₀ d V.pieces)) :=
  nodeFactsR_step Λ hd k _ (elemInvR_combTreeKR Λ hd k)

end PhaseComp

end SymPlGH.Evaluation.Odd.Record
