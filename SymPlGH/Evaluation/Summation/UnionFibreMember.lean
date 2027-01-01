module

public import SymPlGH.Evaluation.Summation.UnionFibreDefs

/-!
# A union of fibres of tables indexed by the members of a finite group

See Lemma 14.36 (the decoration clause: the union over the values `k` of the top label of the fibre `{τ = k}` with the
table at the member `k`), with the definitions by unions and by fibres of Lemma 12.9.

When the values of the fibres are numbered by an equivalence `eG` of a finite type of members and the label at a tuple
of the domain is the code of a value exactly at the number of the member `g z`, the union of the fibres at a key and a
table is the domain where the table at the member `g z` holds (`foldRel_unionBlocks_member`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Summation

variable {r : ℕ} {κ : Type} (nG nt : ℕ) (tabAt : κ → ℕ → Fin nG → ℕ) (ℓAt : κ → ℕ) (code : Fin nG → Fin r) (dk : κ)
  {n d : ℕ} (dom : (Fin n → Fin d) → Prop) (base : ℕ → (Fin n → Fin d) → Prop) (lab : ℕ → (Fin n → Fin d) → Fin r)

/-- **The union at a key and a table at the member of a tuple** among the unions placed at `s₀`, every table of a key
earlier: where the label of the key at a tuple of the domain is the code of a value exactly at the number of the
member `g z`, the domain where the table of the key at the table and some member holds and that member is `g z`. -/
theorem foldRel_unionBlocks_member (defs : FoldDefs r) (keys : List κ) (s₀ : ℕ)
    (hblk : (defs.drop s₀).take (keys.length * nt * (nG + 1)) = unionBlocks nG nt tabAt ℓAt code dk keys s₀)
    (hlen : s₀ + keys.length * nt * (nG + 1) ≤ defs.length) (htab : ∀ a ∈ keys, ∀ t < nt, ∀ m, tabAt a t m < s₀)
    {i t : ℕ} (hi : i < keys.length) (ht : t < nt) {G : Type} (eG : G ≃ Fin nG) (g : (Fin n → Fin d) → G)
    (hcode : ∀ z, dom z → ∀ m, lab (ℓAt keys[i]) z = code m ↔ m = eG (g z)) (z : Fin n → Fin d) :
    FoldRel dom base lab defs (s₀ + (i * nt + t) * (nG + 1) + nG) z ↔
      dom z ∧ ∃ μ : G, FoldRel dom base lab defs (tabAt keys[i] t (eG μ)) z ∧ μ = g z := by
  rw [foldRel_unionBlocks nG nt tabAt ℓAt code dk dom base lab defs keys s₀ hblk hlen htab hi ht z]
  constructor
  · rintro ⟨hd, m, hm, hl⟩
    have e := (hcode z hd m).mp hl
    refine ⟨hd, g z, ?_, rfl⟩
    rw [← e]
    exact hm
  · rintro ⟨hd, μ, hm, rfl⟩
    exact ⟨hd, eG (g z), hm, (hcode z hd _).mpr rfl⟩

end SymPlGH.Evaluation.Summation
