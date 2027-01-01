module

public import SymPlGH.Even.Direct.CExprMapSig
public import SymPlGH.Paper.Section14PlusWrapCrossDropKind
public import SymPlGH.Paper.Section14WrapCrossChiWordExpand

/-!
# Mapping the crossing constructors of a whole string (Lemma 14.51)

A change of signature and replacement of readers by kind act separately on
the parts of each gate. The casts in the definitions of the crossings keep
their word equalities.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.Evaluation.Odd.Record

variable {n : ℕ} {S S' : CouponSignature n} (f : Fin S.coupons → Fin S'.coupons)
  (hin : ∀ k, S'.input (f k) = S.input k) (hout : ∀ k, S'.output (f k) = S.output k)
  (P : Fin n → Bool)

theorem mapSig_crossPinvXW {Y Yd : List (Fin n)} {c c₁ : Fin n}
    (rc : OExpr S [] (Y ++ Yd)) (E : OExpr S (Yd ++ [c]) ([c₁] ++ Yd)) (rk : OExpr S (Yd ++ Y) []) :
    Expr.mapSig f hin hout (crossPinvXW rc E rk) =
      crossPinvXW (Expr.mapSig f hin hout rc) (Expr.mapSig f hin hout E) (Expr.mapSig f hin hout rk) := by
  simp only [crossPinvXW, Expr.mapSig, mapSig_castSource]

theorem readDropK_crossPinvXW {Y Yd : List (Fin n)} {c c₁ : Fin n}
    (rc : OExpr S [] (Y ++ Yd)) (E : OExpr S (Yd ++ [c]) ([c₁] ++ Yd)) (rk : OExpr S (Yd ++ Y) []) :
    readDropK P (crossPinvXW rc E rk) =
      crossPinvXW (readDropK P rc) (readDropK P E) (readDropK P rk) := by
  simp only [crossPinvXW, readDropK, readDropK_castSource]

theorem mapSig_crossDualXW {Y : List (Fin n)} {c c₁ c'₀ c'₁ : Fin n}
    (cA : OExpr S [] [c₁, c'₁]) (L : OExpr S ([] ++ (Y ++ [c₁])) ([c] ++ Y)) (kA : OExpr S [c'₀, c] []) :
    Expr.mapSig f hin hout (crossDualXW cA L kA) =
      crossDualXW (Expr.mapSig f hin hout cA) (Expr.mapSig f hin hout L) (Expr.mapSig f hin hout kA) := by
  simp only [crossDualXW, Expr.mapSig, mapSig_castSource]

theorem mapSig_readDropK_crossDualXW {Y : List (Fin n)} {c c₁ c'₀ c'₁ : Fin n}
    (cA : OExpr S [] [c₁, c'₁]) (L : OExpr S ([] ++ (Y ++ [c₁])) ([c] ++ Y)) (kA : OExpr S [c'₀, c] []) :
    Expr.mapSig f hin hout (readDropK P (crossDualXW cA L kA)) =
      crossDualXW (Expr.mapSig f hin hout (readDropK P cA))
        (Expr.mapSig f hin hout (readDropK P L))
        (Expr.mapSig f hin hout (readDropK P kA)) := by
  simp only [crossDualXW, readDropK, readDropK_castSource, Expr.mapSig, mapSig_castSource]

theorem mapSig_crossRightXW {Y : List (Fin n)} {c c₁ : Fin n}
    (p : OExpr S ([] ++ ([c] ++ Y)) (Y ++ ([c₁] ++ []))) :
    Expr.mapSig f hin hout (crossRightXW p) =
      crossRightXW (Expr.mapSig f hin hout p) := by
  simp only [crossRightXW, Expr.mapSig, mapSig_castSource]

theorem readDropK_crossRightXW {Y : List (Fin n)} {c c₁ : Fin n}
    (p : OExpr S ([] ++ ([c] ++ Y)) (Y ++ ([c₁] ++ []))) :
    readDropK P (crossRightXW p) =
      crossRightXW (readDropK P p) := by
  simp only [crossRightXW, readDropK, readDropK_castSource]

theorem mapSig_crossLeftXW {Y : List (Fin n)} {c c₁ : Fin n}
    (E : OExpr S (Y ++ [c]) ([c₁] ++ Y)) :
    Expr.mapSig f hin hout (crossLeftXW E) =
      crossLeftXW (Expr.mapSig f hin hout E) := by
  simp only [crossLeftXW, Expr.mapSig, mapSig_castSource]

theorem readDropK_crossLeftXW {Y : List (Fin n)} {c c₁ : Fin n}
    (E : OExpr S (Y ++ [c]) ([c₁] ++ Y)) :
    readDropK P (crossLeftXW E) =
      crossLeftXW (readDropK P E) := by
  simp only [crossLeftXW, readDropK, readDropK_castSource]

theorem mapSig_chiGXW {Y : List (Fin n)} {c₀ c₁ c'₀ c'₁ : Fin n}
    (XR : OExpr S (([] ++ ([c₀] ++ Y)) ++ []) (Y ++ [c₁]))
    (XD : OExpr S ([c'₀] ++ (Y ++ [])) ([] ++ (Y ++ [c'₁])))
    (h₁ : [c'₀] ++ ((([] ++ ([c₀] ++ Y)) ++ []) ++ [c₁]) = ([c'₀] ++ [c₀]) ++ (Y ++ [c₁]))
    (h₂ : ([c'₀] ++ (Y ++ [])) ++ ([c₁] ++ [c₁]) = [c'₀] ++ ((Y ++ [c₁]) ++ [c₁])) :
    Expr.mapSig f hin hout (chiGXW XR XD h₁ h₂) =
      chiGXW (Expr.mapSig f hin hout XR) (Expr.mapSig f hin hout XD) h₁ h₂ := by
  simp only [chiGXW, Expr.mapSig, mapSig_castSource]

theorem readDropK_chiGXW {Y : List (Fin n)} {c₀ c₁ c'₀ c'₁ : Fin n}
    (XR : OExpr S (([] ++ ([c₀] ++ Y)) ++ []) (Y ++ [c₁]))
    (XD : OExpr S ([c'₀] ++ (Y ++ [])) ([] ++ (Y ++ [c'₁])))
    (h₁ : [c'₀] ++ ((([] ++ ([c₀] ++ Y)) ++ []) ++ [c₁]) = ([c'₀] ++ [c₀]) ++ (Y ++ [c₁]))
    (h₂ : ([c'₀] ++ (Y ++ [])) ++ ([c₁] ++ [c₁]) = [c'₀] ++ ((Y ++ [c₁]) ++ [c₁])) :
    readDropK P (chiGXW XR XD h₁ h₂) =
      chiGXW (readDropK P XR) (readDropK P XD) h₁ h₂ := by
  simp only [chiGXW, readDropK, readDropK_castSource]

theorem mapSig_sideChiGXW {Y : List (Fin n)} {c₀ c₁ c'₀ c'₁ : Fin n}
    (XR : OExpr S (([] ++ ([c₀] ++ Y)) ++ []) (Y ++ [c₁]))
    (XD : OExpr S ([c'₀] ++ (Y ++ [])) ([] ++ (Y ++ [c'₁])))
    (h : ([c'₀] ++ (Y ++ [])) ++ [c₁] = [c'₀] ++ (Y ++ [c₁])) :
    Expr.mapSig f hin hout (sideChiGXW XR XD h) =
      sideChiGXW (Expr.mapSig f hin hout XR) (Expr.mapSig f hin hout XD) h := by
  simp only [sideChiGXW, Expr.mapSig, mapSig_castSource]

theorem readDropK_sideChiGXW {Y : List (Fin n)} {c₀ c₁ c'₀ c'₁ : Fin n}
    (XR : OExpr S (([] ++ ([c₀] ++ Y)) ++ []) (Y ++ [c₁]))
    (XD : OExpr S ([c'₀] ++ (Y ++ [])) ([] ++ (Y ++ [c'₁])))
    (h : ([c'₀] ++ (Y ++ [])) ++ [c₁] = [c'₀] ++ (Y ++ [c₁])) :
    readDropK P (sideChiGXW XR XD h) =
      sideChiGXW (readDropK P XR) (readDropK P XD) h := by
  simp only [sideChiGXW, readDropK, readDropK_castSource]

theorem mapSig_rotChiGW {Y CR CL CR' CL' YL : List (Fin n)}
    (SL : OExpr S CL' (YL ++ CL)) (SR : OExpr S (CR ++ YL) (Y ++ CR'))
    (h : (CR ++ YL) ++ CL = CR ++ (YL ++ CL)) :
    Expr.mapSig f hin hout (rotChiGW SL SR h) =
      rotChiGW (Expr.mapSig f hin hout SL) (Expr.mapSig f hin hout SR) h := by
  simp only [rotChiGW, Expr.mapSig, mapSig_castSource]

theorem readDropK_rotChiGW {Y CR CL CR' CL' YL : List (Fin n)}
    (SL : OExpr S CL' (YL ++ CL)) (SR : OExpr S (CR ++ YL) (Y ++ CR'))
    (h : (CR ++ YL) ++ CL = CR ++ (YL ++ CL)) :
    readDropK P (rotChiGW SL SR h) =
      rotChiGW (readDropK P SL) (readDropK P SR) h := by
  simp only [rotChiGW, readDropK, readDropK_castSource]


end SymPlGH.Paper.Section14Record
