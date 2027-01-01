module

public import SymPlGH.Paper.Section14RecordPlusRunsEntranceStrands

/-!
# Labels of the letters of a compressed expression, kept by its joins

Every letter of an expression carries a label read off its leaf (`leafLab`): a letter of an identity, a cup or a cap
the label of its port at its place (`portLab`), the two letters of a marker the label of the code of its leg (`mk`),
and a target letter of a local tensor the label of the marker on that leg. The joins of an expression keep the labels
(`JoinsPres`) when those of its parts do and every composite joins letters of equal labels (`joinsPres_comp`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

section Labels

variable {n : ℕ} {S : CouponSignature n} {W : Type} (lf : ℕ → Option (CExpr S)) (portLab : ℕ × Bool → ℕ → W)
  (mk : ℕ → W) (none₀ : W)

/-- **The label of a letter**, read off the leaf at its place. -/
def leafLab (x : ℕ × ℕ) : W :=
  match lf x.1 with
  | some (.identity p) => portLab p x.2
  | some (.cup p) => portLab p x.2
  | some (.cap p) => portLab p x.2
  | some (.table l _ _) => mk l
  | some (.occ k) =>
      match lf (x.1 + 1 + (x.2 - (S.input k).length)) with
      | some (.table l _ _) => mk l
      | _ => none₀
  | _ => none₀

/-- The leaves at their places: the leaves of the expression `c` whose leaves are numbered from `o`. -/
def AgreeLf (c : CExpr S) (o : ℕ) : Prop := ∀ e ∈ leavesFrom c o, lf e.1 = some e.2

variable (ws : WordProgram)

/-- **The joins keep the labels.** -/
def JoinsPres (c : CExpr S) (o : ℕ) : Prop :=
  ∀ x y, JoinsAt ws c o x y → leafLab lf portLab mk none₀ x = leafLab lf portLab mk none₀ y

variable {lf portLab mk none₀ ws}

theorem AgreeLf.left {f g : CExpr S} {o : ℕ} (h : AgreeLf lf (.comp f g) o) : AgreeLf lf f o :=
  fun e he => h e (by simp [leavesFrom, he])

theorem AgreeLf.right {f g : CExpr S} {o : ℕ} (h : AgreeLf lf (.comp f g) o) : AgreeLf lf g (o + leafCount f) :=
  fun e he => h e (by simp [leavesFrom, he])

theorem AgreeLf.tleft {f g : CExpr S} {o : ℕ} (h : AgreeLf lf (.tensor f g) o) : AgreeLf lf f o :=
  fun e he => h e (by simp [leavesFrom, he])

theorem AgreeLf.tright {f g : CExpr S} {o : ℕ} (h : AgreeLf lf (.tensor f g) o) : AgreeLf lf g (o + leafCount f) :=
  fun e he => h e (by simp [leavesFrom, he])

theorem AgreeLf.leaf {c : CExpr S} {o : ℕ} (h : AgreeLf lf c o) (hc : leavesFrom c o = [(o, c)]) : lf o = some c :=
  h (o, c) (by rw [hc]; simp)

/-- **The joins of a composite keep the labels** when those of its parts do and the composite joins letters of
equal labels. -/
theorem joinsPres_comp {f g : CExpr S} {o : ℕ} (hf : JoinsPres lf portLab mk none₀ ws f o)
    (hg : JoinsPres lf portLab mk none₀ ws g (o + leafCount f))
    (hz : ∀ k, k < (tgtL ws f o).length → k < (srcLs ws g (o + leafCount f)).length →
      leafLab lf portLab mk none₀ ((tgtL ws f o).getD k (0, 0)) =
        leafLab lf portLab mk none₀ ((srcLs ws g (o + leafCount f)).getD k (0, 0))) :
    JoinsPres lf portLab mk none₀ ws (.comp f g) o := by
  rintro x y ⟨φ, h | h | ⟨k, a, b, hx, hy, -⟩⟩
  · exact hf x y ⟨φ, h⟩
  · exact hg x y ⟨φ, h⟩
  · have h1 : k < (tgtL ws f o).length := by rw [length_tgtL]; exact (List.getElem?_eq_some_iff.mp hx).1
    have h2 : k < (srcLs ws g (o + leafCount f)).length := by
      rw [length_srcLs]; exact (List.getElem?_eq_some_iff.mp hy).1
    have e1 : (tgtL ws f o).getD k (0, 0) = x := by simp [tgtL, List.getD_eq_getElem?_getD, hx]
    have e2 : (srcLs ws g (o + leafCount f)).getD k (0, 0) = y := by simp [srcLs, List.getD_eq_getElem?_getD, hy]
    rw [← e1, ← e2]; exact hz k h1 h2

theorem joinsPres_tensor {f g : CExpr S} {o : ℕ} (hf : JoinsPres lf portLab mk none₀ ws f o)
    (hg : JoinsPres lf portLab mk none₀ ws g (o + leafCount f)) :
    JoinsPres lf portLab mk none₀ ws (.tensor f g) o := by
  rintro x y ⟨φ, h | h⟩
  · exact hf x y ⟨φ, h⟩
  · exact hg x y ⟨φ, h⟩

theorem joinsPres_identity (w : ℕ × Bool) (o : ℕ) : JoinsPres lf portLab mk none₀ ws (.identity w) o :=
  fun _ _ ⟨_, h⟩ => h.elim

theorem joinsPres_cup (w : ℕ × Bool) (o : ℕ) : JoinsPres lf portLab mk none₀ ws (.cup w) o :=
  fun _ _ ⟨_, h⟩ => h.elim

theorem joinsPres_cap (w : ℕ × Bool) (o : ℕ) : JoinsPres lf portLab mk none₀ ws (.cap w) o :=
  fun _ _ ⟨_, h⟩ => h.elim

theorem joinsPres_occ (k : Fin S.coupons) (o : ℕ) : JoinsPres lf portLab mk none₀ ws (.occ k) o :=
  fun _ _ ⟨_, h⟩ => h.elim

theorem joinsPres_assoc {f g h : CExpr S} {o : ℕ} (hp : JoinsPres lf portLab mk none₀ ws (.comp (.comp f g) h) o) :
    JoinsPres lf portLab mk none₀ ws (.comp f (.comp g h)) o :=
  fun x y hj => hp x y ((joinsAt_assoc f g h o x y).mp hj)

/-- The label of a letter of a leaf on a port. -/
theorem leafLab_port {o j : ℕ} {c : CExpr S} {p : ℕ × Bool} (hc : lf o = some c)
    (hp : c = .identity p ∨ c = .cup p ∨ c = .cap p) : leafLab lf portLab mk none₀ (o, j) = portLab p j := by
  rcases hp with rfl | rfl | rfl <;> simp [leafLab, hc]

/-- The label of a letter of a marker. -/
theorem leafLab_table {o j l : ℕ} {s t : ℕ × Bool} (hc : lf o = some (.table l s t)) :
    leafLab lf portLab mk none₀ (o, j) = mk l := by
  simp [leafLab, hc]

end Labels

section Ports

variable {n : ℕ} {S : CouponSignature n} {W : Type} {lf : ℕ → Option (CExpr S)} {portLab : ℕ × Bool → ℕ → W}
  {mk : ℕ → W} {none₀ : W} {ws : WordProgram}

variable (portLab ws) in
/-- **The labels of the letters of a list of ports**, port after port. -/
def portLetters (ps : List (ℕ × Bool)) : List W :=
  ps.flatMap fun p => (List.range (portWordAt ws p).length).map (portLab p)

theorem labels_identity (w : ℕ × Bool) (o : ℕ) (h : AgreeLf lf (CExpr.identity (S := S) w) o) :
    (tgtL ws (CExpr.identity (S := S) w) o).map (leafLab lf portLab mk none₀) = portLetters portLab ws [w] ∧
    (srcLs ws (CExpr.identity (S := S) w) o).map (leafLab lf portLab mk none₀) = portLetters portLab ws [w] := by
  have hc := h.leaf (c := CExpr.identity w) rfl
  have e : ∀ j, leafLab lf portLab mk none₀ (o, j) = portLab w j := fun j => leafLab_port hc (Or.inl rfl)
  constructor <;> simp [tgtL, srcLs, runTgt, runSrc, lettersAt, portLetters, e, Function.comp_def]

theorem labels_cup (w : ℕ × Bool) (o : ℕ) (h : AgreeLf lf (CExpr.cup (S := S) w) o) :
    (tgtL ws (CExpr.cup (S := S) w) o).map (leafLab lf portLab mk none₀) =
      (List.range (portWordAt ws w).length).map (portLab w) ++
        ((List.range (portWordAt ws w).length).map (portLab w)).reverse := by
  have hc := h.leaf (c := CExpr.cup w) rfl
  have e : ∀ j, leafLab lf portLab mk none₀ (o, j) = portLab w j := fun j => leafLab_port hc (Or.inr (Or.inl rfl))
  simp [tgtL, runTgt, lettersAt, e, Function.comp_def, List.map_reverse]

theorem labels_cap (w : ℕ × Bool) (o : ℕ) (h : AgreeLf lf (CExpr.cap (S := S) w) o) :
    (srcLs ws (CExpr.cap (S := S) w) o).map (leafLab lf portLab mk none₀) =
      ((List.range (portWordAt ws w).length).map (portLab w)).reverse ++
        (List.range (portWordAt ws w).length).map (portLab w) := by
  have hc := h.leaf (c := CExpr.cap w) rfl
  have e : ∀ j, leafLab lf portLab mk none₀ (o, j) = portLab w j := fun j => leafLab_port hc (Or.inr (Or.inr rfl))
  simp [srcLs, runSrc, lettersAt, e, Function.comp_def, List.map_reverse]

end Ports

end SymPlGH.Paper.Section14Record
