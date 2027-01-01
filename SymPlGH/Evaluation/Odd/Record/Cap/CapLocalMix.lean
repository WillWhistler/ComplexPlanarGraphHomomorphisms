module

public import SymPlGH.Evaluation.Odd.Record.LabelDecode
public import SymPlGH.Evaluation.Odd.Record.KindTokens

/-!
# Labels mixed position by position

See Theorem 12.10. A word of codes is the code of labels exactly
when each symbol fits its position (`LabelDecode`). So for every choice, at each position, of labels whose code
is taken there, some labels have exactly these codes (`exists_codeTuple_mix`): the labels of a closed expression
are a product over the positions.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

variable {n : ℕ} {S : CouponSignature n} {G : Type} [Fintype G] {readers : Fin n → ℕ} {d : ℕ}

/-- The check of a key list succeeds iff the lists have equal length and each entry is valid. -/
theorem checkK_iff (valid : List ℕ) (rc : ℕ → ℕ) (K cs : List ℕ) :
    checkK valid rc K cs = true ↔
      ∃ h : K.length = cs.length, ∀ (i : ℕ) (hi : i < K.length), okKind valid rc K[i] (cs[i]'(h ▸ hi)) = true := by
  unfold checkK
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  constructor
  · rintro ⟨h, hall⟩
    refine ⟨h, fun i hi => ?_⟩
    have hmem : (K[i], cs[i]'(h ▸ hi)) ∈ K.zip cs := by
      rw [List.mem_iff_getElem]
      exact ⟨i, by simp [List.length_zip, h]; omega, by simp⟩
    exact hall _ hmem
  · rintro ⟨h, hall⟩
    refine ⟨h, fun p hp => ?_⟩
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hp
    simp only [List.length_zip] at hi
    simp only [List.getElem_zip]
    exact hall i (by omega)

/-- **Labels mixed position by position**: for every choice of labels at each position, some labels have, at
every position, the code of the labels chosen there. -/
theorem exists_codeTuple_mix (code : G ↪ Fin d) (hr : ∀ a, readers a ≤ d) (e : Expr S [] [])
    (src : Fin (Expr.arity e) → Expr.Labels G readers e) :
    ∃ ℓ : Expr.Labels G readers e, ∀ i, Expr.codeTuple code hr e ℓ i = Expr.codeTuple code hr e (src i) i := by
  classical
  let valid : List ℕ := (Finset.univ : Finset G).toList.map fun g => (code g).val
  let rc : ℕ → ℕ := fun a => if h : a < n then readers ⟨a, h⟩ else 0
  have hvalid : ∀ c : ℕ, c ∈ valid ↔ ∃ g : G, (code g).val = c := by
    intro c
    simp [valid]
  have hrc : ∀ a : Fin n, rc a.val = readers a := fun a => by simp [rc, a.isLt]
  let cs : List (Fin d) := List.ofFn fun i => Expr.codeTuple code hr e (src i) i
  have hlen : (Expr.kindIdx e).length = Expr.arity e := Expr.length_kindIdx e
  have hck : checkK valid rc ((Expr.kindIdx e).map Fin.val) (cs.map Fin.val) = true := by
    rw [checkK_iff]
    refine ⟨by simp [cs, hlen], fun i hi => ?_⟩
    have hi' : i < Expr.arity e := by simpa [hlen] using hi
    have h1 := checkK_encode code hr valid rc hvalid hrc e (src ⟨i, hi'⟩)
    rw [checkK_iff] at h1
    obtain ⟨hl, hall⟩ := h1
    have := hall i (by simpa using hi)
    simpa [cs, Expr.codeTuple] using this
  obtain ⟨ℓ, hℓ⟩ := eq_encode_of_checkK code hr valid rc hvalid hrc e cs hck
  have hf : Expr.codeTuple code hr e ℓ = fun i => Expr.codeTuple code hr e (src i) i := by
    apply List.ofFn_injective
    rw [Expr.ofFn_codeTuple, ← hℓ]
  exact ⟨ℓ, fun i => congrFun hf i⟩

end SymPlGH.Evaluation.Odd.Record
