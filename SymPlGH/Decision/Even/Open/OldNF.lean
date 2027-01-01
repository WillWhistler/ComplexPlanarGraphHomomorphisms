module

public import SymPlGH.Even.Direct.PassageTable

/-!
# The normal form of the old content

Theorem 42.1 and Lemma 14.20 (the expansions `Σ_ν J_ν(ω_{B_ν} ⊗ ω_{A_ν})`, `J_ν : B_ν A_ν → Y`, where `B_ν, A_ν`
are currents on `R, L` respectively or omitted; the single-letter checks give this form for every
allowed state on every old word; a disk with only old content has state
`J(ω_B ⊗ ω_A)` where `J` is natural for both physical wires and `B, A` are at most one current each on `R, L`
respectively).

* `NFTerm`, `NFTerm.word`, `vacProd`, `NFTerm.state`: a term `J(ω_B ⊗ ω_A)` and its state.
* `OldNF`: every generated state on an old word is a finite sum of such terms, with bank vacua and generated maps
  natural for the passages of both strands.
* `NFData`, `NFData.IsNF`: the normal form of one state, closed under zero, sums, scalar multiples and congruence on
  the valid assignments (`IsNF.zero`, `IsNF.add`, `IsNF.smul`, `IsNF.listSum`, `IsNF.congr`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Decision.Even.Open

open SymPlGH.Record.Direct

section NF

/-- **A term of the normal form** `J(ω_B ⊗ ω_A)` (Lemma 14.20; Theorem 42.1): an optional current of the bank of
`R` (`B`), an optional current of the bank of `L` (`A`), and the map `J` from their word `B A` to the word of the
state (rows: assignments of the state's word; columns: assignments of `B A`). -/
structure NFTerm where
  B : Option Letter
  A : Option Letter
  J : List ℕ → List ℕ → ℂ

/-- The word `B A` of the vacua of a term. -/
def NFTerm.word (τ : NFTerm) : Word := τ.B.toList ++ τ.A.toList

/-- The product of the vacua at an assignment of `B A` (`vac M a` the entry of `ω_M` at the coordinate `a`). -/
def vacProd (vac : Letter → ℕ → ℂ) : Word → List ℕ → ℂ
  | [], _ => 1
  | M :: W, a :: rest => vac M a * vacProd vac W rest
  | _ :: _, [] => 0

/-- The state of a term: `y ↦ Σ_{b a} J(y, b a) ω_B(b) ω_A(a)`. -/
def NFTerm.state (dim : ℕ → ℕ) (vac : Letter → ℕ → ℂ) (τ : NFTerm) (y : List ℕ) : ℂ :=
  sumOver dim τ.word (fun ba => τ.J y ba * vacProd vac τ.word ba)

/-- **The old content has a normal form** (Theorem 42.1; Lemma 14.20): every generated state `t` on an old word
`Y` is a finite sum of terms `J(ω_B ⊗ ω_A)` whose vacua are vacua of currents of the bank of `R` (`B`) and of `L`
(`A`), and whose maps `J : B A → Y` are generated and natural for the passages of both strands. -/
def OldNF (dim : ℕ → ℕ) (q : ℕ) (pass : Bool → Blocks ℂ) (bank : Bool → Letter → Prop)
    (vac : Letter → ℕ → ℂ) (GenSt : Word → (List ℕ → ℂ) → Prop)
    (GenMap : Word → Word → (List ℕ → List ℕ → ℂ) → Prop) : Prop :=
  ∀ (Y : Word) (t : List ℕ → ℂ), GenSt Y t →
    ∃ terms : List NFTerm, (∀ y, Valid dim Y y → t y = (terms.map fun τ => τ.state dim vac y).sum) ∧
      ∀ τ ∈ terms, (∀ M ∈ τ.B, bank true M) ∧ (∀ M ∈ τ.A, bank false M) ∧ GenMap τ.word Y τ.J ∧
        ∀ sh, IsNaturalMap dim q (pass sh) τ.word Y τ.J

end NF

/-- **The data of the normal form**: the dimensions of the letters, the colours `q` of the strands, the passage
blocks of the two strands, the currents of the two banks (`bank true` the bank of `R`, `bank false` that of `L`),
their vacua, and the generated maps between words, read on assignments. -/
structure NFData where
  dim : ℕ → ℕ
  q : ℕ
  pass : Bool → Blocks ℂ
  bank : Bool → Letter → Prop
  vac : Letter → ℕ → ℂ
  GenMap : Word → Word → (List ℕ → List ℕ → ℂ) → Prop

/-- A natural map times a scalar is natural. -/
theorem nfNatural_smul {dim : ℕ → ℕ} {n : ℕ} {h : Blocks ℂ} {X Y : Word} {f : List ℕ → List ℕ → ℂ}
    (nf : IsNaturalMap dim n h X Y f) (c : ℂ) : IsNaturalMap dim n h X Y fun y x => c * f y x := by
  intro i j hi hj y' x vy vx
  have e := nf i j hi hj y' x vy vx
  calc sumOver dim Y (fun y => wordBlock n h Y j i y' y * (c * f y x))
      = sumOver dim Y (fun y => c * (wordBlock n h Y j i y' y * f y x)) :=
        sumOver_congr dim Y fun y _ => by ring
    _ = c * sumOver dim X (fun x' => f y' x' * wordBlock n h X j i x' x) := by rw [sumOver_mul_left, e]
    _ = sumOver dim X (fun x' => c * f y' x' * wordBlock n h X j i x' x) := by
        rw [← sumOver_mul_left]; exact sumOver_congr dim X fun x' _ => by ring

/-- The term with its map multiplied by a scalar. -/
def NFTerm.smul (c : ℂ) (τ : NFTerm) : NFTerm := ⟨τ.B, τ.A, fun y x => c * τ.J y x⟩

/-- Scaling a normal form term keeps its word. -/
theorem NFTerm.smul_word (c : ℂ) (τ : NFTerm) : (τ.smul c).word = τ.word := rfl

/-- Scaling a normal form term scales its state. -/
theorem NFTerm.state_smul (dim : ℕ → ℕ) (vac : Letter → ℕ → ℂ) (c : ℂ) (τ : NFTerm) (y : List ℕ) :
    (τ.smul c).state dim vac y = c * τ.state dim vac y := by
  simp only [NFTerm.state, NFTerm.smul_word]
  rw [← sumOver_mul_left]
  exact sumOver_congr dim _ fun _ _ => by simp only [NFTerm.smul]; ring

namespace NFData

variable (d : NFData)

/-- **A term of the normal form of a state on `Y`**: its vacua are currents of the right banks, and its map is
generated and natural for the passages of both strands. -/
def Term (Y : Word) (τ : NFTerm) : Prop :=
  (∀ M ∈ τ.B, d.bank true M) ∧ (∀ M ∈ τ.A, d.bank false M) ∧ d.GenMap τ.word Y τ.J ∧
    ∀ sh, IsNaturalMap d.dim d.q (d.pass sh) τ.word Y τ.J

/-- **A state with the normal form** (for Theorem 42.1): on the valid assignments of `Y`, a finite sum of the states of
terms of the normal form. -/
def IsNF (Y : Word) (t : List ℕ → ℂ) : Prop :=
  ∃ terms : List NFTerm, (∀ y, Valid d.dim Y y → t y = (terms.map fun τ => τ.state d.dim d.vac y).sum) ∧
    ∀ τ ∈ terms, d.Term Y τ

variable {d}

/-- Normal forms are invariant under changing the state off valid assignments. -/
theorem IsNF.congr {Y : Word} {t t' : List ℕ → ℂ} (h : d.IsNF Y t) (e : ∀ y, Valid d.dim Y y → t y = t' y) :
    d.IsNF Y t' := by
  obtain ⟨terms, hs, ht⟩ := h
  exact ⟨terms, fun y hy => (e y hy).symm.trans (hs y hy), ht⟩

/-- Normal forms are invariant under rewriting the word by an equality. -/
theorem IsNF.cast {W W' : Word} {t : List ℕ → ℂ} (h : d.IsNF W t) (e : W = W') : d.IsNF W' t := e ▸ h

/-- The zero state is a normal form. -/
theorem IsNF.zero (Y : Word) : d.IsNF Y fun _ => 0 :=
  ⟨[], fun _ _ => by simp, fun _ h => absurd h (List.not_mem_nil)⟩

/-- Normal forms are closed under addition. -/
theorem IsNF.add {Y : Word} {t s : List ℕ → ℂ} (ht : d.IsNF Y t) (hs : d.IsNF Y s) :
    d.IsNF Y fun y => t y + s y := by
  obtain ⟨T, eT, gT⟩ := ht
  obtain ⟨S, eS, gS⟩ := hs
  refine ⟨T ++ S, fun y hy => ?_, fun τ hτ => ?_⟩
  · show t y + s y = _
    rw [eT y hy, eS y hy, List.map_append, List.sum_append]
  · rcases List.mem_append.1 hτ with h | h
    · exact gT τ h
    · exact gS τ h

/-- When generated kernels are closed under scalars, normal forms are closed under scalar
    multiplication. -/
theorem IsNF.smul (hs : ∀ {X Y : Word} {J : List ℕ → List ℕ → ℂ} (c : ℂ), d.GenMap X Y J →
      d.GenMap X Y fun y x => c * J y x)
    {Y : Word} {t : List ℕ → ℂ} (ht : d.IsNF Y t) (c : ℂ) : d.IsNF Y fun y => c * t y := by
  obtain ⟨T, eT, gT⟩ := ht
  refine ⟨T.map (NFTerm.smul c), fun y hy => ?_, fun τ hτ => ?_⟩
  · show c * t y = _
    rw [eT y hy, List.map_map, ← List.sum_map_mul_left]
    congr 1
    exact List.map_congr_left fun τ _ => (NFTerm.state_smul d.dim d.vac c τ y).symm
  · obtain ⟨σ, hσ, rfl⟩ := List.mem_map.1 hτ
    obtain ⟨hB, hA, hG, hN⟩ := gT σ hσ
    exact ⟨hB, hA, hs c hG, fun sh => nfNatural_smul (hN sh) c⟩

/-- Normal forms are closed under list sums. -/
theorem IsNF.listSum {ι : Type*} {Y : Word} (l : List ι) (f : ι → List ℕ → ℂ) (h : ∀ i ∈ l, d.IsNF Y (f i)) :
    d.IsNF Y fun y => (l.map fun i => f i y).sum := by
  induction l with
  | nil => exact (IsNF.zero Y).congr fun _ _ => by simp
  | cons a l ih =>
    refine (IsNF.add (h a List.mem_cons_self) (ih fun i hi => h i (List.mem_cons_of_mem a hi))).congr ?_
    intro y _
    simp

end NFData

end SymPlGH.Decision.Even.Open
