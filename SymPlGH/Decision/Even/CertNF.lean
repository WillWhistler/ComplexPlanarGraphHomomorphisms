module

public import SymPlGH.Decision.Even.CertEntIds

/-!
# Natural maps and the normal form of an old coupon

See Section 42. A map `J : X → Y` between words is
stored as a `dim Y × dim X` slot; its naturality squares for one strand are the identities
`h^Y_{ji} J = J h^X_{ji}` (`natMapIds`, `naturalMap_of_ids`). A coupon `S` (a state on `Y`, a `dim Y × 1` slot)
in normal form is a finite sum `S = Σ_ν J_ν (ω_{B,ν} ⊗ ω_{A,ν})` of natural maps applied to at most one vacuum of
each bank, stored as `dim × 1` slots (`nfDecIds`, `nfDec_of_ids`).
-/

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Even.Cert

open SymPlGH.Decision.Compile SymPlGH.Decision.Compile.Bal Finset SymPlGH.Record.Direct

variable {mat : ℕ → FM} {rows cols : ℕ → ℕ}

/-- A sum of token terms over a list evaluating at one size evaluates to the sum of their values. -/
theorem ev_sumToksL {β : Type*} {o : MOps FM} (ho : ∀ r c F G, o.add r c F G = fbox r c (F + G))
    {r c : ℕ} {T : β → List MTok} {F : β → FM} (hF : ∀ m, Boxed r c (F m)) :
    ∀ (l : List β), l ≠ [] → (∀ m ∈ l, Ev o rows cols (T m) (r, c, F m)) →
      Ev o rows cols (sumToks (l.map T)) (r, c, (l.map F).sum)
  | [], h, _ => absurd rfl h
  | [m], _, hT => by
    have := hT m (List.mem_singleton_self m)
    simpa [sumToks] using this
  | m :: m' :: l, _, hT => by
    have ih := ev_sumToksL ho hF (m' :: l) (List.cons_ne_nil _ _) fun x hx => hT x (List.mem_cons_of_mem _ hx)
    have hm := hT m List.mem_cons_self
    have := Ev.add hm ih rfl rfl
    refine this.congr ?_
    simp only [List.map_cons, List.sum_cons, ho]
    congr 2
    have hs : Boxed r c ((m' :: l).map F).sum :=
      boxed_list_sum _ fun G hG => by obtain ⟨y, -, rfl⟩ := List.mem_map.1 hG; exact hF y
    refine fbox_of_boxed ?_
    intro i j hij
    simp only [Pi.add_apply]
    rw [hF m i j hij, zero_add]
    exact hs i j hij

/-! ### Natural maps -/

variable (q : ℕ) (u : ℕ → ℕ)

/-- **The naturality identities of a map** `J : X → Y` (slot `J`, `dim Y × dim X`) for the strand whose
passages give the letters `lsY`, `lsX`: `h^Y_{ji} J = J h^X_{ji}` for all colours. -/
def natMapIds (lsY lsX : List (ℕ × ℕ)) (J : ℕ) : List (List MTok × List MTok) :=
  (List.range q).flatMap fun j => (List.range q).map fun i =>
    (bin (wbT q u lsY j i) (slotTok J) 2, bin (slotTok J) (wbT q u lsX j i) 2)

variable {q u} (dim : ℕ → ℕ) (slotOf : Letter → ℕ)

/-- If every letter slot of a word is `dim · q × q · dim`, so is every slot listed by `lettersOf`. -/
theorem sizes_lettersOf {W : Word} (hl : ∀ x ∈ W, rows (slotOf x) = dim x.1 * q ∧ cols (slotOf x) = q * dim x.1) :
    ∀ x ∈ lettersOf dim slotOf W, rows x.2 = x.1 * q ∧ cols x.2 = q * x.1 := by
  intro x hx
  obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hx
  exact hl z hz

/-- **The naturality identities give a natural map** (`IsNaturalMap`, the naturality square of Theorem 42.1). -/
theorem naturalMap_of_ids (hq : 0 < q) (hu : ∀ k < q, rows (u k) = q ∧ cols (u k) = 1 ∧ mat (u k) = unitCol q k)
    (X Y : Word) (hlX : ∀ x ∈ X, rows (slotOf x) = dim x.1 * q ∧ cols (slotOf x) = q * dim x.1)
    (hlY : ∀ x ∈ Y, rows (slotOf x) = dim x.1 * q ∧ cols (slotOf x) = q * dim x.1) {J : ℕ}
    (hJ : rows J = (dimsOf dim Y).prod ∧ cols J = (dimsOf dim X).prod)
    (h : ∀ e ∈ natMapIds q u (lettersOf dim slotOf Y) (lettersOf dim slotOf X) J, PairAt mat rows cols e) :
    IsNaturalMap dim q (hbOf (q := q) dim slotOf mat) X Y
      (fun y x => mat J (flatOf (dimsOf dim Y) y) (flatOf (dimsOf dim X) x)) := by
  intro i j hi hj y' x hy' hx
  have evY := ev_wbT hq hu (lettersOf dim slotOf Y) (sizes_lettersOf dim slotOf hlY) j i hj hi
  have evX := ev_wbT hq hu (lettersOf dim slotOf X) (sizes_lettersOf dim slotOf hlX) j i hj hi
  rw [lettersOf_dims] at evY evX
  have eJ : Ev (fOps mat) rows cols (slotTok J) ((dimsOf dim Y).prod, (dimsOf dim X).prod, mat J) := by
    have := ev_slot (o := fOps mat) (rows := rows) (cols := cols) J
    rwa [hJ.1, hJ.2] at this
  have e1 := Ev.mul evY eJ rfl
  have e2 := Ev.mul eJ evX rfl
  have hm : (bin (wbT q u (lettersOf dim slotOf Y) j i) (slotTok J) 2,
      bin (slotTok J) (wbT q u (lettersOf dim slotOf X) j i) 2) ∈
        natMapIds q u (lettersOf dim slotOf Y) (lettersOf dim slotOf X) J :=
    List.mem_flatMap.2 ⟨j, List.mem_range.2 hj, List.mem_map.2 ⟨i, List.mem_range.2 hi, rfl⟩⟩
  have := pairAt_eq e1 e2 (h _ hm)
  have hfy := flatOf_lt (valid_forall₂ hy')
  have hfx := flatOf_lt (valid_forall₂ hx)
  have e := congrFun (congrFun this (flatOf (dimsOf dim Y) y')) (flatOf (dimsOf dim X) x)
  simp only [fbox, hfy, hfx, and_self, ↓reduceIte, fOps] at e
  have lhs : sumOver dim Y (fun y => wordBlock q (hbOf (q := q) dim slotOf mat) Y j i y' y *
      mat J (flatOf (dimsOf dim Y) y) (flatOf (dimsOf dim X) x)) =
      fmul (dimsOf dim Y).prod (dimsOf dim Y).prod (dimsOf dim X).prod (wbF q mat (lettersOf dim slotOf Y) j i)
        (mat J) (flatOf (dimsOf dim Y) y') (flatOf (dimsOf dim X) x) := by
    rw [SymPlGH.Record.Direct.sumOver_congr dim (g := fun y => wbF q mat (lettersOf dim slotOf Y) j i
      (flatOf (dimsOf dim Y) y') (flatOf (dimsOf dim Y) y) * mat J (flatOf (dimsOf dim Y) y) (flatOf (dimsOf dim X) x))
      Y (fun y hy => by rw [wb_entry dim slotOf Y y' y hy' hy j i hj hi]),
      sumOver_eq_flat dim (fun z => wbF q mat (lettersOf dim slotOf Y) j i (flatOf (dimsOf dim Y) y') z *
        mat J z (flatOf (dimsOf dim X) x)) Y]
    simp [fmul, hfy, hfx]
  have rhs : sumOver dim X (fun x' => mat J (flatOf (dimsOf dim Y) y') (flatOf (dimsOf dim X) x') *
      wordBlock q (hbOf (q := q) dim slotOf mat) X j i x' x) =
      fmul (dimsOf dim Y).prod (dimsOf dim X).prod (dimsOf dim X).prod (mat J) (wbF q mat (lettersOf dim slotOf X) j i)
        (flatOf (dimsOf dim Y) y') (flatOf (dimsOf dim X) x) := by
    rw [SymPlGH.Record.Direct.sumOver_congr dim (g := fun x' => mat J (flatOf (dimsOf dim Y) y')
      (flatOf (dimsOf dim X) x') * wbF q mat (lettersOf dim slotOf X) j i (flatOf (dimsOf dim X) x')
        (flatOf (dimsOf dim X) x)) X (fun x' hx' => by rw [wb_entry dim slotOf X x' x hx' hx j i hj hi]),
      sumOver_eq_flat dim (fun z => mat J (flatOf (dimsOf dim Y) y') z *
        wbF q mat (lettersOf dim slotOf X) j i z (flatOf (dimsOf dim X) x)) X]
    simp [fmul, hfy, hfx]
  rw [lhs, rhs]
  exact e

/-! ### The normal form of a coupon -/

/-- A vacuum of a term: none (the tensor unit) or `(oriented letter, slot)`, a state on the one-letter word. -/
abbrev NFVac := Option (Letter × ℕ)

/-- A term `J (ω_B ⊗ ω_A)` of a normal form: `(slot of J, ω_B, ω_A)`. -/
abbrev NFTerm := ℕ × NFVac × NFVac

/-- The word of a vacuum. -/
def vacWord (v : NFVac) : Word := v.elim [] fun b => [b.1]

/-- The input word `B A` of the map of a term. -/
def termWord (t : NFTerm) : Word := vacWord t.2.1 ++ vacWord t.2.2

/-- The tokens of a vacuum (`1` for the tensor unit). -/
def vacToks (v : NFVac) : List MTok := v.elim [(1, 1, 0)] fun b => slotTok b.2

/-- The dimension of a vacuum. -/
def vacDim (v : NFVac) : ℕ := v.elim 1 fun b => dim b.1.1

/-- The column of a vacuum. -/
def vacM (mat : ℕ → FM) (v : NFVac) : FM := v.elim (fid 1) fun b => mat b.2

/-- The tokens of a term `J (ω_B ⊗ ω_A)`. -/
def termToks (t : NFTerm) : List MTok := bin (slotTok t.1) (bin (vacToks t.2.1) (vacToks t.2.2) 3) 2

/-- **The normal-form identity** `S = Σ_ν J_ν (ω_{B,ν} ⊗ ω_{A,ν})` of a coupon in slot `S`. -/
def nfDecIds (S : ℕ) (terms : List NFTerm) : List (List MTok × List MTok) :=
  [(slotTok S, sumToks (terms.map termToks))]

/-- The dimension of the word of a normal form term is the product of the dimensions of its two
    vacua. -/
theorem termWord_dims (t : NFTerm) : (dimsOf dim (termWord t)).prod = vacDim dim t.2.1 * vacDim dim t.2.2 := by
  rcases t with ⟨J, _ | B, _ | A⟩ <;> simp [termWord, vacWord, vacDim, dimsOf]

/-- The token expression of a vacuum evaluates to its column. -/
theorem ev_vacToks {v : NFVac} (hv : ∀ b, v = some b → rows b.2 = dim b.1.1 ∧ cols b.2 = 1) :
    Ev (fOps mat) rows cols (vacToks v) (vacDim dim v, 1, vacM mat v) := by
  rcases v with _ | b
  · exact ev_id 1
  · have := ev_slot (o := fOps mat) (rows := rows) (cols := cols) b.2
    rw [(hv b rfl).1, (hv b rfl).2] at this
    exact this

/-- **The normal-form identity gives the normal form** of the coupon, entry by entry. -/
theorem nfDec_of_ids {S d : ℕ} {terms : List NFTerm} (hne : terms ≠ []) (hS : rows S = d ∧ cols S = 1)
    (hJ : ∀ t ∈ terms, rows t.1 = d ∧ cols t.1 = (dimsOf dim (termWord t)).prod)
    (hv : ∀ t ∈ terms, (∀ b, t.2.1 = some b → rows b.2 = dim b.1.1 ∧ cols b.2 = 1) ∧
      (∀ b, t.2.2 = some b → rows b.2 = dim b.1.1 ∧ cols b.2 = 1))
    (h : ∀ e ∈ nfDecIds S terms, PairAt mat rows cols e) :
    ∀ a < d, mat S a 0 = (terms.map fun t => ∑ c ∈ range (vacDim dim t.2.1 * vacDim dim t.2.2),
      mat t.1 a c * fkron (vacDim dim t.2.1) 1 (vacDim dim t.2.2) 1 (vacM mat t.2.1) (vacM mat t.2.2) c 0).sum := by
  intro a ha
  have eS : Ev (fOps mat) rows cols (slotTok S) (d, 1, mat S) := by
    have := ev_slot (o := fOps mat) (rows := rows) (cols := cols) S
    rwa [hS.1, hS.2] at this
  have eT : ∀ t ∈ terms, Ev (fOps mat) rows cols (termToks t) (d, 1, fmul d (vacDim dim t.2.1 * vacDim dim t.2.2) 1
      (mat t.1) (fkron (vacDim dim t.2.1) 1 (vacDim dim t.2.2) 1 (vacM mat t.2.1) (vacM mat t.2.2))) := by
    intro t ht
    have eJ : Ev (fOps mat) rows cols (slotTok t.1) (d, vacDim dim t.2.1 * vacDim dim t.2.2, mat t.1) := by
      have := ev_slot (o := fOps mat) (rows := rows) (cols := cols) t.1
      rwa [(hJ t ht).1, (hJ t ht).2, termWord_dims] at this
    have eK := Ev.kron (ev_vacToks (mat := mat) dim (hv t ht).1) (ev_vacToks (mat := mat) dim (hv t ht).2)
    exact (Ev.mul eJ eK rfl).congr rfl
  have eSum := ev_sumToksL (fun _ _ _ _ => rfl) (fun t => boxed_fmul _ _ _ _ _) terms hne eT
  have := pairAt_eq eS eSum (h _ List.mem_cons_self)
  have e := congrFun (congrFun this a) 0
  simp only [fbox, ha, zero_lt_one, and_self, ↓reduceIte] at e
  rw [e, list_sum_apply]
  congr 1
  refine List.map_congr_left fun t _ => ?_
  simp [fmul, ha]

end SymPlGH.Decision.Even.Cert
