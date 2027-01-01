module

public import SymPlGH.Paper.Section14Rule3Lemma

/-!
# The map of Rule 3 for a wire of the port bent into the front (Lemma 14.52)

Where a wire of the port of `Δ'` is bent into the front, the values of `Δ` and `Δ'` lie in different spaces, and the
equation `val_Δ(z, c) = κ' · val_Δ'(z, c'')` of Lemma 14.52 is read through the map `J : ρ ↦ (ρ ⊗ 1) ∘ (1 ⊗ u)`, `u` the
chosen unit vector of the bent wire and its leg. In the coordinates of the values (the probe rows at the lines of the
port, in the fixed unit vectors) `J` is `v' ↦ v' ∘ (1 ⊗ u_W)`: the coordinate of `J v'` at a line `sp` of the port is
the coordinate of `v'` at `sp` followed by the line of the bent leg (`bentMap`, `bentOut`).

* `bendFront_port_word`: the words of the port before and after the bend are one word;
* `rule3_bendFront_entry_ne_zero_iff`, `rule3_bendFront_ne_zero_iff`: the coordinates vanish together;
* `bentExt_injective`, `bentMap_bijOn`: **`J` is bijective on the space of the value of `Δ'`** (`bentSpace`);
* `rule3_bendFront_bentMap`: **`val_Δ(z, c) = κ' · J(val_Δ'(z, c''))`**, the bent clause of `Rule3Clauses`;
* `Rule3BentAt`, `rule3BentAt_of`: the three facts together, with `val_Δ ≠ 0 ⟺ J(val_Δ') ≠ 0` where `κ' ≠ 0`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.StepsDiscs

open Matrix SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

section Generic

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {M : MoritaLines R laws}
  {hsize : ∀ b, 0 < M.size b} (ML : MultLines M hsize) {n : ℕ} {H : Type} [Group H]
  {T : LiftedLetters R n H} {S : CouponSignature n}
  {mat : ∀ k, Matrix (WordIdx T.dim (S.output k)) (WordIdx T.dim (S.input k)) L.K}
  {A : H → Matrix R.Reg R.Reg L.K} (K : LoopCaps R laws T S mat A) {readers : Fin n → ℕ}
  (hreaders : ∀ l a, R.readerCount (T.lo l a) = readers a) {act : H → R.Perms → R.Perms}

/-- **The words of the port before and after the bend are one word**: the lift past the pair word of the bent letter
is the lift itself. -/
theorem bendFront_port_word (ρ : H) (p : List (Fin n)) (a : Fin n) :
    T.word p (leftLift T.σ (p ++ []) ρ * 1) = T.word p (leftLift T.σ (p ++ [K.dual a]) (leftLift T.σ [a] ρ)) := by
  congr 1
  rw [mul_one, List.append_nil, leftLift_append, ← leftLift_append T.σ [K.dual a] [a] ρ]
  exact congrArg _ (K.leftLift_pair a ρ).symm

/-- **A coordinate of the disc with the bent wire does not vanish exactly when the coordinate of the smaller disc at
the line of the port followed by the line of the bent leg does not** (Lemma 14.52, a wire of the port bent into the
front): the bent clause of `Rule3Clauses`, with `κ' ≠ 0`. -/
theorem rule3_bendFront_entry_ne_zero_iff (hcl : Rule3Clauses ML K hreaders act) (ρ : H) {p v' : List (Fin n)}
    (a : Fin n) (D' : Expr S (p ++ [K.dual a]) v') (μ' : Expr.Labels R.Perms readers D') (tw' : TSel readers)
    (htw' : TSel.letters tw' = v') (i : Fin (readers a)) (i' : Fin (readers (K.dual a)))
    (hfront : ∀ x ∈ v' ++ [a], ∀ l, M.isLine (T.lo l x)) (hdl : ∀ l, M.isLine (T.lo l (K.dual a)))
    (c c'' : Fin M.blocks) (hc'' : M.leftOf [slotAt hreaders (leftLift T.σ [a] ρ) a i] c = some c'')
    (hκ : letterCupConst ML (T.word [K.dual a, a] (leftLift T.σ [K.dual a, a] ρ))
      [slotAt hreaders (leftLift T.σ [K.dual a] (leftLift T.σ [a] ρ)) (K.dual a) i',
        slotAt hreaders (leftLift T.σ [a] ρ) a i] c ≠ 0)
    (sp : SelWord R) (esp : sp.letters = T.word p (leftLift T.σ (p ++ []) ρ * 1))
    (esp' : sp.letters = T.word p (leftLift T.σ (p ++ [K.dual a]) (leftLift T.σ [a] ρ)))
    (b : Fin M.blocks) (ι : M.MIdx sp b c) (j : Fin (M.size b)) (o : M.UnitIdx)
    (ht' : M.leftOf [slotAt hreaders (leftLift T.σ [K.dual a] (leftLift T.σ [a] ρ)) (K.dual a) i'] c'' = some c) :
    stationRow ML T mat A readers hreaders ρ (bendFrontE K a D') (bendFrontLabels K act ρ a D' μ' i' i)
        (tw' ++ [⟨a, i⟩]) (by rw [tsel_letters_append, htw']; rfl) c
        ⟨T.word p (leftLift T.σ (p ++ []) ρ * 1) ++ T.word [] (leftLift T.σ [] ρ * 1),
          M.basisOfPair ⟨⟨sp, esp⟩, ⟨[], rfl⟩, b, c, c, ι, ⟨rfl⟩, j, ⟨0, hsize c⟩⟩⟩ o ⟨c, ⟨0, hsize c⟩⟩ ≠ 0 ↔
      stationRow ML T mat A readers hreaders (leftLift T.σ [a] ρ) D' μ' tw' htw' c''
          ⟨T.word p (leftLift T.σ (p ++ [K.dual a]) (leftLift T.σ [a] ρ)) ++
              T.word [K.dual a] (leftLift T.σ [K.dual a] (leftLift T.σ [a] ρ)),
            M.basisOfPair ⟨⟨sp, esp'⟩, ⟨[slotAt hreaders (leftLift T.σ [K.dual a] (leftLift T.σ [a] ρ))
              (K.dual a) i'], rfl⟩, b, c, c'', ι, M.lineIdx _ c c'' ht', j, ⟨0, hsize c''⟩⟩⟩
          o ⟨c'', ⟨0, hsize c''⟩⟩ ≠ 0 := by
  rw [(hcl.2.2.2 ρ a D' μ' tw' htw' i i' hfront hdl c c'' hc'').2.1 sp esp esp' b ι j o ht']
  exact ⟨fun h h0 => h (by rw [h0, mul_zero]), fun h => mul_ne_zero hκ h⟩

/-- **The value of the disc with the bent wire at the station `c` does not vanish exactly when the value of the smaller
disc at the station `c''` does not** (Lemma 14.52, a wire of the port bent into the front), over the lines of the port:
some coordinate of `val_Δ(z, c)` at a line of the port is not zero exactly when some coordinate of `val_Δ'(z, c'')` at
a line of the port followed by the line of the bent leg is not zero; `κ' ≠ 0`. -/
theorem rule3_bendFront_ne_zero_iff (hcl : Rule3Clauses ML K hreaders act) (ρ : H) {p v' : List (Fin n)}
    (a : Fin n) (D' : Expr S (p ++ [K.dual a]) v') (μ' : Expr.Labels R.Perms readers D') (tw' : TSel readers)
    (htw' : TSel.letters tw' = v') (i : Fin (readers a)) (i' : Fin (readers (K.dual a)))
    (hfront : ∀ x ∈ v' ++ [a], ∀ l, M.isLine (T.lo l x)) (hdl : ∀ l, M.isLine (T.lo l (K.dual a)))
    (c c'' : Fin M.blocks) (hc'' : M.leftOf [slotAt hreaders (leftLift T.σ [a] ρ) a i] c = some c'')
    (ht' : M.leftOf [slotAt hreaders (leftLift T.σ [K.dual a] (leftLift T.σ [a] ρ)) (K.dual a) i'] c'' = some c)
    (hκ : letterCupConst ML (T.word [K.dual a, a] (leftLift T.σ [K.dual a, a] ρ))
      [slotAt hreaders (leftLift T.σ [K.dual a] (leftLift T.σ [a] ρ)) (K.dual a) i',
        slotAt hreaders (leftLift T.σ [a] ρ) a i] c ≠ 0) :
    (∃ (sp : SelWord R) (esp : sp.letters = T.word p (leftLift T.σ (p ++ []) ρ * 1)) (b : Fin M.blocks)
        (ι : M.MIdx sp b c) (j : Fin (M.size b)) (o : M.UnitIdx),
      stationRow ML T mat A readers hreaders ρ (bendFrontE K a D') (bendFrontLabels K act ρ a D' μ' i' i)
          (tw' ++ [⟨a, i⟩]) (by rw [tsel_letters_append, htw']; rfl) c
          ⟨T.word p (leftLift T.σ (p ++ []) ρ * 1) ++ T.word [] (leftLift T.σ [] ρ * 1),
            M.basisOfPair ⟨⟨sp, esp⟩, ⟨[], rfl⟩, b, c, c, ι, ⟨rfl⟩, j, ⟨0, hsize c⟩⟩⟩ o ⟨c, ⟨0, hsize c⟩⟩ ≠ 0) ↔
    (∃ (sp : SelWord R) (esp' : sp.letters = T.word p (leftLift T.σ (p ++ [K.dual a]) (leftLift T.σ [a] ρ)))
        (b : Fin M.blocks) (ι : M.MIdx sp b c) (j : Fin (M.size b)) (o : M.UnitIdx),
      stationRow ML T mat A readers hreaders (leftLift T.σ [a] ρ) D' μ' tw' htw' c''
          ⟨T.word p (leftLift T.σ (p ++ [K.dual a]) (leftLift T.σ [a] ρ)) ++
              T.word [K.dual a] (leftLift T.σ [K.dual a] (leftLift T.σ [a] ρ)),
            M.basisOfPair ⟨⟨sp, esp'⟩, ⟨[slotAt hreaders (leftLift T.σ [K.dual a] (leftLift T.σ [a] ρ))
              (K.dual a) i'], rfl⟩, b, c, c'', ι, M.lineIdx _ c c'' ht', j, ⟨0, hsize c''⟩⟩⟩
          o ⟨c'', ⟨0, hsize c''⟩⟩ ≠ 0) := by
  constructor
  · rintro ⟨sp, esp, b, ι, j, o, h⟩
    have esp' := esp.trans (bendFront_port_word K ρ p a)
    exact ⟨sp, esp', b, ι, j, o, (rule3_bendFront_entry_ne_zero_iff ML K hreaders hcl ρ a D' μ' tw' htw' i i' hfront hdl
      c c'' hc'' hκ sp esp esp' b ι j o ht').mp h⟩
  · rintro ⟨sp, esp', b, ι, j, o, h⟩
    have esp := esp'.trans (bendFront_port_word K ρ p a).symm
    exact ⟨sp, esp, b, ι, j, o, (rule3_bendFront_entry_ne_zero_iff ML K hreaders hcl ρ a D' μ' tw' htw' i i' hfront hdl
      c c'' hc'' hκ sp esp esp' b ι j o ht').mpr h⟩


/-! ## The map of Rule 3 for a wire of the port -/

variable (M) in
/-- **The coordinates of a value at a station `c` with the port word `w`**: a line `s` of the port over `w`, a left
block `b`, a multiplicity index of `s` at `(b, c)`, a left index at `b` and a unit index of the front. -/
abbrev BentIdx (w : List (Fin R.letters)) (c : Fin M.blocks) : Type :=
  Σ (s : {s : SelWord R // s.letters = w}) (b : Fin M.blocks), M.MIdx s.1 b c × Fin (M.size b) × M.UnitIdx

/-- **The coordinates of the value of the disc with the bent wire** at the station `c`: the coordinate at a line `sp`
of the port, the right index `0` at `c`. -/
def bentOut (ρ : H) (p : List (Fin n)) (c : Fin M.blocks) :
    M.PRow →ₗ[L.K] (BentIdx M (T.word p (leftLift T.σ (p ++ []) ρ * 1)) c → L.K) where
  toFun V x := V ⟨T.word p (leftLift T.σ (p ++ []) ρ * 1) ++ T.word [] (leftLift T.σ [] ρ * 1),
    M.basisOfPair ⟨x.1, ⟨[], rfl⟩, x.2.1, c, c, x.2.2.1, ⟨rfl⟩, x.2.2.2.1, ⟨0, hsize c⟩⟩⟩ x.2.2.2.2 ⟨c, ⟨0, hsize c⟩⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The index of the value of the smaller disc at a coordinate of the map of Rule 3: the line `sp` of the port
followed by the line of the bent leg at the number `i'`, the station `c''` on the right. -/
def bentExt (ρ : H) (p : List (Fin n)) (a : Fin n) (i' : Fin (readers (K.dual a))) (c c'' : Fin M.blocks)
    (ht' : M.leftOf [slotAt hreaders (leftLift T.σ [K.dual a] (leftLift T.σ [a] ρ)) (K.dual a) i'] c'' = some c)
    (x : BentIdx M (T.word p (leftLift T.σ (p ++ []) ρ * 1)) c) :
    (Σ u : List (Fin R.letters), M.BasisIdx u) × M.UnitIdx × M.UnitIdx :=
  (⟨T.word p (leftLift T.σ (p ++ [K.dual a]) (leftLift T.σ [a] ρ)) ++
      T.word [K.dual a] (leftLift T.σ [K.dual a] (leftLift T.σ [a] ρ)),
    M.basisOfPair ⟨⟨x.1.1, x.1.2.trans (bendFront_port_word K ρ p a)⟩,
      ⟨[slotAt hreaders (leftLift T.σ [K.dual a] (leftLift T.σ [a] ρ)) (K.dual a) i'], rfl⟩, x.2.1, c, c'', x.2.2.1,
      M.lineIdx _ c c'' ht', x.2.2.2.1, ⟨0, hsize c''⟩⟩⟩, x.2.2.2.2, ⟨c'', ⟨0, hsize c''⟩⟩)

/-- **The map of Rule 3 for a wire of the port bent into the front** (Lemma 14.52), in coordinates:
`v' ↦ v' ∘ (1 ⊗ u)`, `u` the unit vector of the bent wire at the number `i'` and the station `c''`; the coordinate of
the image at a line `sp` of the port is the coordinate of `v'` at `sp` followed by the line of the bent leg. -/
def bentMap (ρ : H) (p : List (Fin n)) (a : Fin n) (i' : Fin (readers (K.dual a))) (c c'' : Fin M.blocks)
    (ht' : M.leftOf [slotAt hreaders (leftLift T.σ [K.dual a] (leftLift T.σ [a] ρ)) (K.dual a) i'] c'' = some c) :
    M.PRow →ₗ[L.K] (BentIdx M (T.word p (leftLift T.σ (p ++ []) ρ * 1)) c → L.K) where
  toFun V' x := V' (bentExt K hreaders (hsize := hsize) ρ p a i' c c'' ht' x).1
    (bentExt K hreaders (hsize := hsize) ρ p a i' c c'' ht' x).2.1
    (bentExt K hreaders (hsize := hsize) ρ p a i' c c'' ht' x).2.2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- **The space of the value of the smaller disc** at the station `c''` with the bent wire at the number `i'`: the
probe rows that vanish off the coordinates of the map of Rule 3. -/
def bentSpace (ρ : H) (p : List (Fin n)) (a : Fin n) (i' : Fin (readers (K.dual a))) (c c'' : Fin M.blocks)
    (ht' : M.leftOf [slotAt hreaders (leftLift T.σ [K.dual a] (leftLift T.σ [a] ρ)) (K.dual a) i'] c'' = some c) :
    Submodule L.K M.PRow where
  carrier := {V' | ∀ P o q, (∀ x, (P, o, q) ≠ bentExt K hreaders (hsize := hsize) ρ p a i' c c'' ht' x) → V' P o q = 0}
  zero_mem' := fun _ _ _ _ => rfl
  add_mem' := fun {V₁ V₂} h₁ h₂ P o q hx => by
    show V₁ P o q + V₂ P o q = 0
    rw [h₁ P o q hx, h₂ P o q hx, add_zero]
  smul_mem' := fun r V h P o q hx => by
    show r • V P o q = 0
    rw [h P o q hx, smul_zero]

/-- **The coordinates of the map of Rule 3 are distinct indices.** -/
theorem bentExt_injective (ρ : H) (p : List (Fin n)) (a : Fin n) (i' : Fin (readers (K.dual a)))
    (c c'' : Fin M.blocks)
    (ht' : M.leftOf [slotAt hreaders (leftLift T.σ [K.dual a] (leftLift T.σ [a] ρ)) (K.dual a) i'] c'' = some c) :
    Function.Injective (bentExt K hreaders (hsize := hsize) ρ p a i' c c'' ht') := by
  rintro ⟨⟨sp, esp⟩, b, ι, j, o⟩ ⟨⟨sp', esp'⟩, b', ι', j', o'⟩ h
  simp only [bentExt, Prod.mk.injEq] at h
  obtain ⟨h1, h2, -⟩ := h
  subst h2
  have h1' := M.basisOfPair_injective (eq_of_heq (Sigma.mk.inj h1).2)
  simp only [Sigma.mk.injEq, Subtype.mk.injEq] at h1'
  obtain ⟨hs, h1'⟩ := h1'
  subst hs
  simp only [heq_eq_eq, true_and, Sigma.mk.injEq] at h1'
  obtain ⟨hb, h1'⟩ := h1'
  subst hb
  simp only [heq_eq_eq, Sigma.mk.injEq, Prod.mk.injEq, true_and] at h1'
  obtain ⟨rfl, rfl, -⟩ := h1'
  rfl

/-- **The map of Rule 3 is bijective on the space of the value of the smaller disc** (Lemma 14.52, Step 10(b)): it
is injective there, and every family of coordinates is the image of one probe row of that space. -/
theorem bentMap_bijOn (ρ : H) (p : List (Fin n)) (a : Fin n) (i' : Fin (readers (K.dual a))) (c c'' : Fin M.blocks)
    (ht' : M.leftOf [slotAt hreaders (leftLift T.σ [K.dual a] (leftLift T.σ [a] ρ)) (K.dual a) i'] c'' = some c) :
    Function.Bijective ((bentMap K hreaders (hsize := hsize) ρ p a i' c c'' ht').comp
      (bentSpace K hreaders (hsize := hsize) ρ p a i' c c'' ht').subtype) := by
  classical
  set e := bentExt K hreaders (hsize := hsize) ρ p a i' c c'' ht' with he
  have hinj := bentExt_injective K hreaders (hsize := hsize) ρ p a i' c c'' ht'
  refine ⟨fun V₁ V₂ h => ?_, fun f => ?_⟩
  · apply Subtype.ext
    funext P o q
    by_cases hx : ∃ x, (P, o, q) = e x
    · obtain ⟨x, hx⟩ := hx
      have := congrFun h x
      simp only [LinearMap.coe_comp, Submodule.coe_subtype, Function.comp_apply, bentMap, LinearMap.coe_mk,
        AddHom.coe_mk] at this
      rw [← he] at this
      have e1 := congrArg Prod.fst hx
      have e2 := congrArg (fun y => y.2.1) hx
      have e3 := congrArg (fun y => y.2.2) hx
      simp only at e1 e2 e3
      rw [e1, e2, e3]
      exact this
    · push Not at hx
      rw [V₁.2 P o q (fun x h' => hx x h'), V₂.2 P o q (fun x h' => hx x h')]
  · let V : M.PRow := fun P o q => if h : ∃ x, (P, o, q) = e x then f h.choose else 0
    have hV : V ∈ bentSpace K hreaders (hsize := hsize) ρ p a i' c c'' ht' := by
      intro P o q hx
      have : ¬ ∃ x, (P, o, q) = e x := fun ⟨x, h'⟩ => hx x h'
      simp only [V, this, dite_false]
    refine ⟨⟨V, hV⟩, funext fun x => ?_⟩
    have hx : ∃ y, ((e x).1, (e x).2.1, (e x).2.2) = e y := ⟨x, rfl⟩
    show V (e x).1 (e x).2.1 (e x).2.2 = f x
    simp only [V, hx, dite_true]
    exact congrArg f (hinj hx.choose_spec).symm

/-- **The bent clause of Lemma 14.52 as an equation of values**: `val_Δ(z, c) = κ' · J(val_Δ'(z, c''))`, `J` the map of
Rule 3 (`bentMap`), read in the coordinates of the value of the disc with the bent wire (`bentOut`). -/
theorem rule3_bendFront_bentMap (hcl : Rule3Clauses ML K hreaders act) (ρ : H) {p v' : List (Fin n)}
    (a : Fin n) (D' : Expr S (p ++ [K.dual a]) v') (μ' : Expr.Labels R.Perms readers D') (tw' : TSel readers)
    (htw' : TSel.letters tw' = v') (i : Fin (readers a)) (i' : Fin (readers (K.dual a)))
    (hfront : ∀ x ∈ v' ++ [a], ∀ l, M.isLine (T.lo l x)) (hdl : ∀ l, M.isLine (T.lo l (K.dual a)))
    (c c'' : Fin M.blocks) (hc'' : M.leftOf [slotAt hreaders (leftLift T.σ [a] ρ) a i] c = some c'')
    (ht' : M.leftOf [slotAt hreaders (leftLift T.σ [K.dual a] (leftLift T.σ [a] ρ)) (K.dual a) i'] c'' = some c) :
    bentOut (T := T) (hsize := hsize) ρ p c (stationRow ML T mat A readers hreaders ρ (bendFrontE K a D')
        (bendFrontLabels K act ρ a D' μ' i' i) (tw' ++ [⟨a, i⟩]) (by rw [tsel_letters_append, htw']; rfl) c) =
      letterCupConst ML (T.word [K.dual a, a] (leftLift T.σ [K.dual a, a] ρ))
          [slotAt hreaders (leftLift T.σ [K.dual a] (leftLift T.σ [a] ρ)) (K.dual a) i',
            slotAt hreaders (leftLift T.σ [a] ρ) a i] c •
        bentMap K hreaders (hsize := hsize) ρ p a i' c c'' ht'
          (stationRow ML T mat A readers hreaders (leftLift T.σ [a] ρ) D' μ' tw' htw' c'') := by
  funext ⟨⟨sp, esp⟩, b, ι, j, o⟩
  exact (hcl.2.2.2 ρ a D' μ' tw' htw' i i' hfront hdl c c'' hc'').2.1 sp esp _ b ι j o ht'

/-- **Lemma 14.52 for a wire of the port bent into the front, at the map of Rule 3**: the equation
`val_Δ(z, c) = κ' · J(val_Δ'(z, c''))` with `J` bijective on the space of the value of the smaller disc, and, where
`κ' ≠ 0`, `val_Δ(z, c) ≠ 0 ⟺ J(val_Δ'(z, c'')) ≠ 0`. -/
abbrev Rule3BentAt (ρ : H) {p v' : List (Fin n)} (a : Fin n) (D' : Expr S (p ++ [K.dual a]) v')
    (μ' : Expr.Labels R.Perms readers D') (tw' : TSel readers) (htw' : TSel.letters tw' = v') (i : Fin (readers a))
    (i' : Fin (readers (K.dual a))) (c c'' : Fin M.blocks)
    (ht' : M.leftOf [slotAt hreaders (leftLift T.σ [K.dual a] (leftLift T.σ [a] ρ)) (K.dual a) i'] c'' = some c) :
    Prop :=
  bentOut (T := T) (hsize := hsize) ρ p c (stationRow ML T mat A readers hreaders ρ (bendFrontE K a D')
        (bendFrontLabels K act ρ a D' μ' i' i) (tw' ++ [⟨a, i⟩]) (by rw [tsel_letters_append, htw']; rfl) c) =
      letterCupConst ML (T.word [K.dual a, a] (leftLift T.σ [K.dual a, a] ρ))
          [slotAt hreaders (leftLift T.σ [K.dual a] (leftLift T.σ [a] ρ)) (K.dual a) i',
            slotAt hreaders (leftLift T.σ [a] ρ) a i] c •
        bentMap K hreaders (hsize := hsize) ρ p a i' c c'' ht'
          (stationRow ML T mat A readers hreaders (leftLift T.σ [a] ρ) D' μ' tw' htw' c'') ∧
    Function.Bijective ((bentMap K hreaders (hsize := hsize) ρ p a i' c c'' ht').comp
      (bentSpace K hreaders (hsize := hsize) ρ p a i' c c'' ht').subtype) ∧
    (letterCupConst ML (T.word [K.dual a, a] (leftLift T.σ [K.dual a, a] ρ))
          [slotAt hreaders (leftLift T.σ [K.dual a] (leftLift T.σ [a] ρ)) (K.dual a) i',
            slotAt hreaders (leftLift T.σ [a] ρ) a i] c ≠ 0 →
      (bentOut (T := T) (hsize := hsize) ρ p c (stationRow ML T mat A readers hreaders ρ (bendFrontE K a D')
          (bendFrontLabels K act ρ a D' μ' i' i) (tw' ++ [⟨a, i⟩]) (by rw [tsel_letters_append, htw']; rfl) c) ≠ 0 ↔
        bentMap K hreaders (hsize := hsize) ρ p a i' c c'' ht'
          (stationRow ML T mat A readers hreaders (leftLift T.σ [a] ρ) D' μ' tw' htw' c'') ≠ 0))

/-- **The clauses of Lemma 14.52 give it at the map of Rule 3.** -/
theorem rule3BentAt_of (hcl : Rule3Clauses ML K hreaders act) (ρ : H) {p v' : List (Fin n)}
    (a : Fin n) (D' : Expr S (p ++ [K.dual a]) v') (μ' : Expr.Labels R.Perms readers D') (tw' : TSel readers)
    (htw' : TSel.letters tw' = v') (i : Fin (readers a)) (i' : Fin (readers (K.dual a)))
    (hfront : ∀ x ∈ v' ++ [a], ∀ l, M.isLine (T.lo l x)) (hdl : ∀ l, M.isLine (T.lo l (K.dual a)))
    (c c'' : Fin M.blocks) (hc'' : M.leftOf [slotAt hreaders (leftLift T.σ [a] ρ) a i] c = some c'')
    (ht' : M.leftOf [slotAt hreaders (leftLift T.σ [K.dual a] (leftLift T.σ [a] ρ)) (K.dual a) i'] c'' = some c) :
    Rule3BentAt ML K hreaders (act := act) ρ a D' μ' tw' htw' i i' c c'' ht' := by
  have e := rule3_bendFront_bentMap ML K hreaders hcl ρ a D' μ' tw' htw' i i' hfront hdl c c'' hc'' ht'
  refine ⟨e, bentMap_bijOn K hreaders ρ p a i' c c'' ht', fun hκ => ?_⟩
  rw [e]
  exact ⟨fun h h0 => h (by rw [h0, smul_zero]), fun h => smul_ne_zero hκ h⟩

end Generic

end SymPlGH.Paper.StepsDiscs
