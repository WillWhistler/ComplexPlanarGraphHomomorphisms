module

public import SymPlGH.Paper.Section14WrapCrossPinvReads
public import SymPlGH.Paper.Section14WrapCrossChiWord

/-!
# The crossings of the colour wires with a whole string at labels reading its numbers (Lemma 14.51)

At a crossing wrap by a string `w` of several letters the colour passes `w` from its left by `crossRightXW` around the
bent crossing of `w`; its readers are those of the read cup and the read cap of `w`, one pair per colour passing from
the left. At labels whose readers read, place by place, the numbers `ns` of the positions of `w` (`crossReadsPat`, one
pair after another), the colour passing the string carries the readers of `w` at `ns` and factors
(`crossXFac_crossRightXW_reads`), and so do the crossings of a string crossing the branch (`crossXFac_chiGXW_reads`) and
of the colour wires of a side (`crossXFac_sideChiGXW_reads`), the dual colour passing the string carrying them and
factoring.

* `crossReadsPat_add_period`: the numbers of the read layers repeat after each pair;
* `crossXFac_crossRightXW_reads`, `crossXFac_chiGXW_reads`, `crossXFac_sideChiGXW_reads`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.StepsDiscs

open Matrix SymPlGH.Evaluation.Odd.Record RecordDatum SymPlGH.Record.Direct SymPlGH.Paper.Section14Record
open SymPlGH SymPlGH.NativeOwner
open PlanarCounting.Statement (ExactFieldPresentation)

/-- **The numbers of the read layers repeat after each pair of a read cup and a read cap.** -/
theorem crossReadsPat_add_period (m : ℕ) (ns : ℕ → ℕ) (k : ℕ) :
    crossReadsPat m ns (k + 4 * m) = crossReadsPat m ns k := by
  unfold crossReadsPat
  rw [Nat.add_mod_right]

section ChiReads

variable {L : ExactFieldPresentation} {R : RecordDatum L} (laws : R.Laws)
  (lo : Letter → Fin R.letters) (hd : ∀ a, lo (dualLetter a) = R.dual (lo a))

set_option maxHeartbeats 8000000 in
/-- **The colour passing a whole string from its left carries its numbers and factors** (Lemma 14.51): for the bent
crossing of expressions equal with their words to the read cup and the read cap of `w` and of a crossing `E` without
readers carrying the dual string at its numbers, at consistent labels whose readers read the numbers `ns` of the
positions of `w`, the colour passing the string carries the readers of `w` at `ns` from its input (after the colour) to
its output (before the colour) and these readers factor through it. -/
theorem crossXFac_crossRightXW_reads (w : Word) (cups : ∀ b, R.NaturalCoupon laws (SymPlGH.Record.Direct.datumCup R b))
    (caps : ∀ b, R.NaturalCoupon laws (SymPlGH.Record.Direct.datumCap R b))
    (hcup : ∀ a ∈ w, ∀ (n : ℕ) (ℓ : Expr.Labels R.Perms R.readerCount (letterCupOf lo hd a)),
      R.ConsistentNode laws (letterCupOf lo hd a) ℓ →
      CrossFac (R.selAtO laws [lo a, lo (dualLetter a)] (optPos [some n, some n]))
        (R.unitOf laws (letterCupOf lo hd a) ℓ))
    (hcap : ∀ a ∈ w, ∀ (n : ℕ), n < R.readerCount (lo (dualLetter a)) → n < R.readerCount (lo a) →
      ∀ (ℓ : Expr.Labels R.Perms R.readerCount (letterCapOf lo hd a)), R.ConsistentNode laws (letterCapOf lo hd a) ℓ →
      ∃ W : Matrix (R.Reg × WordIdx R.letterDim [lo (dualLetter a), lo a]) (R.Reg × WordIdx R.letterDim []) L.K,
        R.unitOf laws (letterCapOf lo hd a) ℓ * R.selAtO laws [lo (dualLetter a), lo a] (optPos [some n, some n]) *
          W = 1)
    {Y Yd : List (Fin R.letters)} {c c₁ : Fin R.letters} (rc : OExpr R.signature [] (Y ++ Yd))
    (E : OExpr R.signature (Yd ++ [c]) ([c₁] ++ Yd)) (rk : OExpr R.signature (Yd ++ Y) [])
    (hrc : (⟨_, _, rc⟩ : Σ u v, OExpr R.signature u v) = ⟨_, _, readCup lo (letterCupOf lo hd) w⟩)
    (hrk : (⟨_, _, rk⟩ : Σ u v, OExpr R.signature u v) = ⟨_, _, readCap lo (letterCapOf lo hd) w⟩)
    (hYl : Y.length = w.length) (hYdl : Yd.length = w.length) (hEs : readSlots E = []) (ns : ℕ → ℕ)
    (hE : ∀ ℓE, R.ConsistentNode laws E ℓE → R.topLabel E ℓE = 1 ∧
      R.unitOf laws E ℓE * R.selAtO laws (Yd ++ [c])
          (R.appendPosO Yd (fun k => some (ns (w.length - 1 - k))) (fun _ => none)) =
        R.selAtO laws ([c₁] ++ Yd) (R.appendPosO [c₁] (fun _ => none) (fun k => some (ns (w.length - 1 - k)))) *
          R.unitOf laws E ℓE ∧
      ∃ (W : Matrix (R.Reg × WordIdx R.letterDim (Yd ++ [c])) (R.Reg × WordIdx R.letterDim ([c₁] ++ Yd)) L.K),
        R.unitOf laws E ℓE * W = 1) :
    ∀ ℓ, R.ConsistentNode laws (crossRightXW (crossPinvXW rc E rk)) ℓ →
      LayerReads (crossReadsPat w.length ns) (crossRightXW (crossPinvXW rc E rk)) ℓ →
      CrossXFac laws (colPos 1 (fun k => some (ns k))) (strPos Y.length (fun k => some (ns k)))
        (crossRightXW (crossPinvXW rc E rk)) ℓ := by
  intro ℓ hc hr
  have hr' : LayerReads (crossReadsPat w.length ns) (Expr.comp (Expr.tensor (crossPinvXW rc E rk) (Expr.id []))
      (castSource (by simp : Y ++ [c₁] = (Y ++ ([c₁] ++ [])) ++ []) (Expr.tensor (Expr.id Y) (Expr.id [c₁])))) ℓ := hr
  have hrp := ((layerReads_tensor _ _ ℓ.2.1).mp ((layerReads_comp _ _ ℓ).mp hr').1).1
  exact crossXFac_crossRightXW _ hc (crossXFac_crossPinvXW_reads laws lo hd w cups caps hcup hcap rc E rk hrc hrk
    hYl hYdl hEs ns hE ℓ.2.1.2.1 hc.1.1 hrp)

variable {laws}

set_option maxHeartbeats 8000000 in
/-- **The crossings of a whole string crossing the branch carry its numbers and factor** (Lemma 14.51): when the colour
passing the string carries the readers of the string at `ns` and factors at labels reading the numbers of its
positions (it has `4 |w|` readers, one read cup and one read cap), and the dual colour passing it carries them and
factors, the crossings do at labels reading the numbers of the positions. -/
theorem crossXFac_chiGXW_reads {Y : List (Fin R.letters)} {c₀ c₁ c'₀ c'₁ : Fin R.letters}
    {XR : OExpr R.signature (([] ++ ([c₀] ++ Y)) ++ []) (Y ++ [c₁])}
    {XD : OExpr R.signature ([c'₀] ++ (Y ++ [])) ([] ++ (Y ++ [c'₁]))}
    (h₁ : [c'₀] ++ ((([] ++ ([c₀] ++ Y)) ++ []) ++ [c₁]) = ([c'₀] ++ [c₀]) ++ (Y ++ [c₁]))
    (h₂ : ([c'₀] ++ (Y ++ [])) ++ ([c₁] ++ [c₁]) = [c'₀] ++ ((Y ++ [c₁]) ++ [c₁])) (m : ℕ) (ns : ℕ → ℕ)
    (hRs : (readSlots XR).length = 4 * m)
    (hR : ∀ ℓR, R.ConsistentNode laws XR ℓR → LayerReads (crossReadsPat m ns) XR ℓR →
      CrossXFac laws (colPos 1 (fun k => some (ns k))) (strPos Y.length (fun k => some (ns k))) XR ℓR)
    (hD : ∀ ℓD, R.ConsistentNode laws XD ℓD →
      CrossXFac laws (colPos 1 (fun k => some (ns k))) (strPos Y.length (fun k => some (ns k))) XD ℓD)
    (ℓ : Expr.Labels R.Perms R.readerCount (chiGXW XR XD h₁ h₂)) (hc : R.ConsistentNode laws (chiGXW XR XD h₁ h₂) ℓ)
    (hr : LayerReads (crossReadsPat m ns) (chiGXW XR XD h₁ h₂) ℓ) :
    CrossXFac laws (colPos 3 (fun k => some (ns k))) (strPos Y.length (fun k => some (ns k)))
      (chiGXW XR XD h₁ h₂) ℓ := by
  have hr' : LayerReads (crossReadsPat m ns) (Expr.comp (Expr.tensor (Expr.tensor (Expr.id [c'₀]) (Expr.id [c₀])) XR)
      (castSource h₁ (Expr.comp (Expr.tensor (Expr.id [c'₀]) (Expr.tensor XR (Expr.id [c₁])))
        (castSource h₂ (Expr.tensor XD (Expr.tensor (Expr.id [c₁]) (Expr.id [c₁]))))))) ℓ := hr
  obtain ⟨hrA, hrB⟩ := (layerReads_comp _ _ ℓ).mp hr'
  have hP₁ := ((layerReads_tensor _ _ ℓ.2.1).mp hrA).2
  have hl0 : (readSlots (Expr.tensor (Expr.id (S := R.signature) [c'₀]) (Expr.id [c₀]))).length = 0 := rfl
  rw [hl0] at hP₁
  have hlA : (readSlots (Expr.tensor (Expr.tensor (Expr.id (S := R.signature) [c'₀]) (Expr.id [c₀])) XR)).length =
      4 * m := by
    simp [readSlots, hRs]
  rw [hlA] at hrB
  have hrB' := (layerReads_castSource h₁ _ ℓ.2.2 _ (castSourceLabInv_heq h₁ _ ℓ.2.2).symm).mp hrB
  have hP₂ := ((layerReads_tensor _ _ _).mp ((layerReads_tensor _ _ _).mp
    ((layerReads_comp _ _ _).mp hrB').1).2).1
  have hl1 : (readSlots (Expr.id (S := R.signature) [c'₀])).length = 0 := rfl
  rw [hl1] at hP₂
  refine crossXFac_chiGXW h₁ h₂ _ hc (fun ℓR => LayerReads (crossReadsPat m ns) XR ℓR) (fun _ => True) hR
    (fun ℓD hcD _ => hD ℓD hcD) ?_ ?_ trivial
  · exact layerReads_congr (fun k _ => by simp) hP₁
  · exact layerReads_congr (fun k _ => by simp [crossReadsPat_add_period]) hP₂

set_option maxHeartbeats 8000000 in
/-- **The crossings of the colour wires of a side with a whole string carry its numbers and factor** (Lemma 14.51). -/
theorem crossXFac_sideChiGXW_reads {Y : List (Fin R.letters)} {c₀ c₁ c'₀ c'₁ : Fin R.letters}
    {XR : OExpr R.signature (([] ++ ([c₀] ++ Y)) ++ []) (Y ++ [c₁])}
    {XD : OExpr R.signature ([c'₀] ++ (Y ++ [])) ([] ++ (Y ++ [c'₁]))}
    (h : ([c'₀] ++ (Y ++ [])) ++ [c₁] = [c'₀] ++ (Y ++ [c₁])) (m : ℕ) (ns : ℕ → ℕ)
    (hR : ∀ ℓR, R.ConsistentNode laws XR ℓR → LayerReads (crossReadsPat m ns) XR ℓR →
      CrossXFac laws (colPos 1 (fun k => some (ns k))) (strPos Y.length (fun k => some (ns k))) XR ℓR)
    (hD : ∀ ℓD, R.ConsistentNode laws XD ℓD →
      CrossXFac laws (colPos 1 (fun k => some (ns k))) (strPos Y.length (fun k => some (ns k))) XD ℓD)
    (ℓ : Expr.Labels R.Perms R.readerCount (sideChiGXW XR XD h)) (hc : R.ConsistentNode laws (sideChiGXW XR XD h) ℓ)
    (hr : LayerReads (crossReadsPat m ns) (sideChiGXW XR XD h) ℓ) :
    CrossXFac laws (colPos 2 (fun k => some (ns k))) (strPos Y.length (fun k => some (ns k)))
      (sideChiGXW XR XD h) ℓ := by
  have hr' : LayerReads (crossReadsPat m ns) (Expr.comp (Expr.tensor (Expr.id [c'₀]) XR)
      (castSource h (Expr.tensor XD (Expr.id [c₁])))) ℓ := hr
  have hP := ((layerReads_tensor _ _ ℓ.2.1).mp ((layerReads_comp _ _ ℓ).mp hr').1).2
  have hl0 : (readSlots (Expr.id (S := R.signature) [c'₀])).length = 0 := rfl
  rw [hl0] at hP
  exact crossXFac_sideChiGXW h _ hc (hR _ hc.1.2.1 (layerReads_congr (fun k _ => by simp) hP))
    (fun hcD => hD _ hcD)

end ChiReads

end SymPlGH.Paper.StepsDiscs
