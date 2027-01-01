module

public import SymPlGH.Paper.WireSystemRouteBoxJuxtaposition
public import SymPlGH.Even.Direct.WordProgramNodes

/-!
# The rotation of boxes

At the wire system that finite type provides at the matrix of the datum, the boxes are closed under rotation
(Lemma 14.13, the operations on boxes; the paragraph "Boxes" of the proof of Lemma 14.23): a box on `P R` read on
`R P` is a box (`IsBox.rotate`). The string `P` moved to the end is a string of the system, running from the source
`1` to the source `1`, as every wire type of the wire system of Lemma 14.13 does (law (W3), Step 6 of its proof, Lemma 14.19);
at the replay table of the route this is `PathChain letterPath 1 P`. The form of the rotated box is the snake of `P`
with the two vacua carried across `P^∨` by the inverses of the transports `β` (the two maps `β` of the paragraph
"Boxes").
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.WireSystemRoute

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.CopyPartition SymPlGH.TwoSorted
  FieldReaderCycle

/-! ## Word programs reading given words -/

/-- **A word program extended to read a given word** at a new address. -/
theorem exists_push_word : ∀ (w : Word) (p : WordProgram),
    ∃ more : WordProgram, ∃ a, a < (p ++ more).length ∧ (p ++ more).word a = w
  | [], p => ⟨[.empty], p.length, by simp, WordProgram.word_snoc_empty p⟩
  | x :: w, p => by
    obtain ⟨more, a, ha, hw⟩ := exists_push_word w p
    refine ⟨more ++ [.letter x.1 x.2, .cat (p ++ more).length a], (p ++ more).length + 1, by simp; omega, ?_⟩
    have e : p ++ (more ++ [.letter x.1 x.2, .cat (p ++ more).length a]) =
        ((p ++ more) ++ [.letter x.1 x.2]) ++ [.cat (p ++ more).length a] := by simp
    have l : (p ++ more).length + 1 = ((p ++ more) ++ [WordNode.letter x.1 x.2]).length := by simp; omega
    rw [e, l, WordProgram.word_snoc']
    simp only [WordNode.read]
    rw [WordProgram.word_snoc', WordProgram.word_append _ _ ha, hw]
    rfl

/-- **A word program reading every word of a list.** -/
theorem exists_program : ∀ (words : List Word),
    ∃ ws : WordProgram, ∃ addr : Word → ℕ, ∀ w ∈ words, addr w < ws.length ∧ ws.word (addr w) = w
  | [] => ⟨[], fun _ => 0, by simp⟩
  | w :: words => by
    classical
    obtain ⟨ws, addr, h⟩ := exists_program words
    obtain ⟨more, a, ha, hw⟩ := exists_push_word w ws
    refine ⟨ws ++ more, fun v => if v = w then a else addr v, fun v hv => ?_⟩
    by_cases e : v = w
    · subst e
      simp only [ite_true]
      exact ⟨by simpa using ha, hw⟩
    · have hv' : v ∈ words := (List.mem_cons.mp hv).resolve_left e
      simp only [e, ite_false]
      exact ⟨by simp; have := (h v hv').1; omega, by rw [WordProgram.word_append _ _ (h v hv').1, (h v hv').2]⟩

section Route

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q}
  {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q)
      D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T}
    {C : D.RightEntranceCarriers DR.control period phasePeriod}
  {X : RouteEntrance D DL DR C} [Fintype (ClassVariant D DL DR C)]
    [DecidableEq (ClassVariant D DL DR C)]

/-- The replay table of the route at its typing. -/
local notation "𝕋" => routeTable X (routeTyping X)

/-- **The snake of a string past the input of a map is natural**: for `J : U → P R` and
`G : U' Q → Q U`, `Q = P^∨`, both natural for the passages of the two strands, the map `U' → R P` reading
`Σ_(z, u) G(z u, u' p^r) J(z^r r, u)` is natural. -/
theorem isNaturalMap_snake {U U' P Q R : Word} (hQ : Q = WordNode.dualWord P)
    (oldP : ∀ a ∈ P, a.1 ∈ (𝕋).oldLetters) (J G : List ℕ → List ℕ → (routeLetters X).K.K)
    (natJ : ∀ p ∈ (𝕋).strandPasses, IsNaturalMap (𝕋).alphabet.dim p.1 p.2 U (P ++ R) J)
    (natG : ∀ p ∈ (𝕋).strandPasses, IsNaturalMap (𝕋).alphabet.dim p.1 p.2 (U' ++ Q) (Q ++ U) G) :
    ∀ p ∈ (𝕋).strandPasses, IsNaturalMap (𝕋).alphabet.dim p.1 p.2 U' (R ++ P)
      (fun o i => sumOver (𝕋).alphabet.dim Q (fun z => sumOver (𝕋).alphabet.dim U (fun u =>
        G (z ++ u) (i ++ (o.drop R.length).reverse) * J (z.reverse ++ o.take R.length) u))) := by
  subst hQ
  classical
  obtain ⟨ws, addr, hws⟩ := exists_program [[], P, WordNode.dualWord P, U', R, U, P ++ R,
    U' ++ WordNode.dualWord P, WordNode.dualWord P ++ U]
  have w : ∀ v ∈ ([[], P, WordNode.dualWord P, U', R, U, P ++ R, U' ++ WordNode.dualWord P,
      WordNode.dualWord P ++ U] : List Word), ws.word (addr v) = v := fun v hv => (hws v hv).2
  let A' : Alphabet (routeLetters X).K.K := ⟨(𝕋).alphabet.dim, fun l _ _ => if l = 0 then J else G⟩
  have hJ : (Expr.coupon 0 (addr U) (addr (P ++ R))).NDen A' ws (𝕋).strandPasses U
      (ws.word (addr P) ++ [addr R].flatMap ws.word) J := by
    have d := (Expr.den_coupon (A := A') (ws := ws) 0 (addr U) (addr (P ++ R))).cast (w U (by simp))
      (show ws.word (addr (P ++ R)) = ws.word (addr P) ++ [addr R].flatMap ws.word by
        simp [w (P ++ R) (by simp), w P (by simp), w R (by simp)])
    refine ⟨d.congr fun o i _ _ => by simp [A'], fun p hp => ?_⟩
    have n := natJ p hp
    simpa [w P (by simp), w R (by simp)] using n
  have hT : (Expr.coupon 1 (addr (U' ++ WordNode.dualWord P)) (addr (WordNode.dualWord P ++ U))).NDen A' ws
      (𝕋).strandPasses ([addr U'].flatMap ws.word ++ ws.word (addr (WordNode.dualWord P)))
      (ws.word (addr (WordNode.dualWord P)) ++ U) G := by
    have d := (Expr.den_coupon (A := A') (ws := ws) 1 (addr (U' ++ WordNode.dualWord P))
      (addr (WordNode.dualWord P ++ U))).cast
      (show ws.word (addr (U' ++ WordNode.dualWord P)) =
          [addr U'].flatMap ws.word ++ ws.word (addr (WordNode.dualWord P)) by
        simp [w (U' ++ WordNode.dualWord P) (by simp), w U' (by simp), w (WordNode.dualWord P) (by simp)])
      (show ws.word (addr (WordNode.dualWord P ++ U)) = ws.word (addr (WordNode.dualWord P)) ++ U by
        simp [w (WordNode.dualWord P ++ U) (by simp), w (WordNode.dualWord P) (by simp)])
    refine ⟨d.congr fun o i _ _ => by simp [A'], fun p hp => ?_⟩
    have n := natG p hp
    simpa [w U' (by simp), w (WordNode.dualWord P) (by simp)] using n
  have oldQ : MagicBlocks.OnWord (𝕋).oldLetters (ws.word (addr (WordNode.dualWord P))) := by
    rw [w (WordNode.dualWord P) (by simp)]
    intro x hx
    simp only [WordNode.dualWord, List.mem_map, List.mem_reverse] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    exact oldP y hy
  have oldP' : MagicBlocks.OnWord (𝕋).oldLetters (ws.word (addr P)) := by
    rw [w P (by simp)]; exact oldP
  have N := ndn_rotPastE (A := A') (𝕋).strandPasses_mates (w [] (by simp))
    (by rw [w (WordNode.dualWord P) (by simp), w P (by simp)]) oldP' oldQ hJ hT
  intro p hp
  have n := N.2 p hp
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, w P (by simp), w R (by simp),
    w U' (by simp), w (WordNode.dualWord P) (by simp)] at n
  exact n

/-- The word of two factors of the fusion is the string of their base vectors. -/
theorem vacW_pair (a b : Option ℕ) :
    (routeExtraction X).vacW a ++ (routeExtraction X).vacW b = baseWord X (a.toList ++ b.toList) := by
  cases a <;> cases b <;> rfl

/-- The juxtaposed vacua of two factors of the fusion are their base state. -/
theorem vacS_pair {a b : Option ℕ} (ha : ∀ ω ∈ a, ∃ s, ω ∈ (𝕋).vacua s) (hb : ∀ ω ∈ b, ∃ s, ω ∈ (𝕋).vacua s)
    {x : List ℕ} (vx : Valid (𝕋).alphabet.dim ((routeExtraction X).vacW a ++ (routeExtraction X).vacW b) x) :
    (routeExtraction X).vacS a (x.take ((routeExtraction X).vacW a).length) *
        (routeExtraction X).vacS b (x.drop ((routeExtraction X).vacW a).length) =
      baseState X (a.toList ++ b.toList) x := by
  rw [← (routeExtraction X).vlistS_pair vx]
  have v' : Valid (𝕋).alphabet.dim ((routeExtraction X).vlistW [a, b]) x := by
    simpa [ReplayTable.FoldedExtraction.vlistW] using vx
  rw [vlistS_eq_baseState [a, b] (by
    intro o ho
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
    rcases ho with rfl | rfl
    · exact ha
    · exact hb) x v']
  simp

/-- A passage of the two strands is the passage of one of them. -/
theorem strandPasses_cases {p : ℕ × Blocks (routeLetters X).K.K} (hp : p ∈ (𝕋).strandPasses) :
    ∃ s, p = ((𝕋).q, (𝕋).pass s) := by
  simp only [ReplayTable.strandPasses, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · exact ⟨false, rfl⟩
  · exact ⟨true, rfl⟩

/-- **The rotation of a base-vector form, from a map carrying its vacua across `P^∨`**: for a form `J(β_{N'} ⊗ β_N)`
on `P R`, a map `G : U' P^∨ → P^∨ U` of the system carrying the vacua of `U` across `P^∨` to `c ≠ 0` times those of
`U'`, the vector read on `R P` is a base-vector form on the vacua of `U'`. -/
theorem IsBaseVectorForm.rotate_of_carry {P R Q : Word} (hQ : Q = WordNode.dualWord P)
    (oldP : ∀ a ∈ P, a.1 ∈ (𝕋).oldLetters) (oldR : ∀ a ∈ R, a.1 ∈ (𝕋).oldLetters)
    {oR oL fb fa : Option ℕ} (hR : ∀ ω ∈ oR, ω ∈ (𝕋).vacua true) (hL : ∀ ω ∈ oL, ω ∈ (𝕋).vacua false)
    (hb : ∀ ω ∈ fb, ω ∈ (𝕋).vacua true) (ha : ∀ ω ∈ fa, ω ∈ (𝕋).vacua false)
    {J : List ℕ → List ℕ → (routeLetters X).K.K}
    (nat : ∀ s, IsNaturalMap (𝕋).old.dim (𝕋).q ((𝕋).pass s) (baseWord X (oR.toList ++ oL.toList)) (P ++ R) J)
    {G : List ℕ → List ℕ → (routeLetters X).K.K} {c : (routeLetters X).K.K} (hc : c ≠ 0)
    (carry : CarriesVacua (𝕋).alphabet.dim ((routeExtraction X).vacW fb ++ (routeExtraction X).vacW fa) Q
      ((routeExtraction X).vacW oR ++ (routeExtraction X).vacW oL) G
      (fun y => (routeExtraction X).vacS fb (y.take ((routeExtraction X).vacW fb).length) *
        (routeExtraction X).vacS fa (y.drop ((routeExtraction X).vacW fb).length))
      (fun y => (routeExtraction X).vacS oR (y.take ((routeExtraction X).vacW oR).length) *
        (routeExtraction X).vacS oL (y.drop ((routeExtraction X).vacW oR).length)) c)
    (natG : ∀ p ∈ (𝕋).strandPasses, IsNaturalMap (𝕋).alphabet.dim p.1 p.2
      ((routeExtraction X).vacW fb ++ ((routeExtraction X).vacW fa ++ Q))
      ((Q ++ (routeExtraction X).vacW oR) ++ (routeExtraction X).vacW oL) G) :
    IsBaseVectorForm X (R ++ P) fun l => sumOver (𝕋).old.dim (baseWord X (oR.toList ++ oL.toList)) (fun b =>
      J (l.drop R.length ++ l.take R.length) b * baseState X (oR.toList ++ oL.toList) b) := by
  set E := routeExtraction X
  have vacsU : ∀ ω ∈ oR.toList ++ oL.toList, ∃ s, (ω ∈ (𝕋).vacua s) := by
    intro ω hω
    rcases List.mem_append.mp hω with h' | h'
    · exact ⟨true, hR ω (Option.mem_toList.mp h')⟩
    · exact ⟨false, hL ω (Option.mem_toList.mp h')⟩
  have vacsU' : ∀ ω ∈ fb.toList ++ fa.toList, ∃ s, (ω ∈ (𝕋).vacua s) := by
    intro ω hω
    rcases List.mem_append.mp hω with h' | h'
    · exact ⟨true, hb ω (Option.mem_toList.mp h')⟩
    · exact ⟨false, ha ω (Option.mem_toList.mp h')⟩
  have oldU := baseWord_old (X := X) vacsU
  have oldU' := baseWord_old (X := X) vacsU'
  have wU : E.vacW oR ++ E.vacW oL = baseWord X (oR.toList ++ oL.toList) := vacW_pair oR oL
  have wU' : E.vacW fb ++ E.vacW fa = baseWord X (fb.toList ++ fa.toList) := vacW_pair fb fa
  have oldRP : ∀ a ∈ R ++ P, a.1 ∈ (𝕋).oldLetters := fun a ha' => (List.mem_append.mp ha').elim (oldR a) (oldP a)
  have oldPR : ∀ a ∈ P ++ R, a.1 ∈ (𝕋).oldLetters := fun a ha' => (List.mem_append.mp ha').elim (oldP a) (oldR a)
  have natJ : ∀ p ∈ (𝕋).strandPasses, IsNaturalMap (𝕋).alphabet.dim p.1 p.2 (E.vacW oR ++ E.vacW oL) (P ++ R) J := by
    intro p hp
    obtain ⟨s, rfl⟩ := strandPasses_cases hp
    rw [wU]
    exact (𝕋).isNaturalMap_alphabet oldU oldPR (nat s)
  have natG' : ∀ p ∈ (𝕋).strandPasses, IsNaturalMap (𝕋).alphabet.dim p.1 p.2 ((E.vacW fb ++ E.vacW fa) ++ Q)
      (Q ++ (E.vacW oR ++ E.vacW oL)) G := by
    intro p hp
    have n := natG p hp
    simp only [List.append_assoc] at n ⊢
    exact n
  have snake := isNaturalMap_snake (X := X) hQ oldP J G natJ natG'
  refine ⟨fb, fa, fun o i => c⁻¹ * sumOver (𝕋).alphabet.dim Q (fun z => sumOver (𝕋).alphabet.dim
      (E.vacW oR ++ E.vacW oL) (fun u => G (z ++ u) (i ++ (o.drop R.length).reverse) *
        J (z.reverse ++ o.take R.length) u)), hb, ha, fun s => ?_, fun l vl => ?_⟩
  · have n := snake _ (mem_strandPasses s)
    rw [wU'] at n
    exact isNaturalMap_const_mul c⁻¹ (isNaturalMap_old_of_alphabet oldU' oldRP n)
  · have vl' : Valid (𝕋).alphabet.dim (R ++ P) l := valid_alphabet_of_old oldRP vl
    have rot := fedState_rot (G := J) hQ carry l vl'
    unfold fedState at rot
    beta_reduce at rot
    have lhs : ∀ y, sumOver (𝕋).old.dim (baseWord X (oR.toList ++ oL.toList)) (fun b =>
        J y b * baseState X (oR.toList ++ oL.toList) b) =
        sumOver (𝕋).alphabet.dim (E.vacW oR ++ E.vacW oL) (fun b =>
          J y b * (E.vacS oR (b.take (E.vacW oR).length) * E.vacS oL (b.drop (E.vacW oR).length))) := by
      intro y
      rw [(𝕋).sumOver_old_dim _ (wU ▸ oldU), wU]
      refine sumOver_congr _ _ fun b vb => ?_
      rw [vacS_pair (fun ω h => ⟨true, hR ω h⟩) (fun ω h => ⟨false, hL ω h⟩) (by rw [wU]; exact valid_alphabet_of_old oldU vb)]
    have rhs : sumOver (𝕋).old.dim (baseWord X (fb.toList ++ fa.toList)) (fun b =>
        (c⁻¹ * sumOver (𝕋).alphabet.dim Q (fun z => sumOver (𝕋).alphabet.dim
          (E.vacW oR ++ E.vacW oL) (fun u => G (z ++ u) (b ++ (l.drop R.length).reverse) *
            J (z.reverse ++ l.take R.length) u))) * baseState X (fb.toList ++ fa.toList) b) =
        c⁻¹ * sumOver (𝕋).alphabet.dim (E.vacW fb ++ E.vacW fa) (fun b =>
          sumOver (𝕋).alphabet.dim Q (fun z => sumOver (𝕋).alphabet.dim
            (E.vacW oR ++ E.vacW oL) (fun u => G (z ++ u) (b ++ (l.drop R.length).reverse) *
              J (z.reverse ++ l.take R.length) u)) *
            (E.vacS fb (b.take (E.vacW fb).length) * E.vacS fa (b.drop (E.vacW fb).length))) := by
      rw [(𝕋).sumOver_old_dim _ (wU' ▸ oldU'), wU', ← sumOver_mul_left]
      refine sumOver_congr _ _ fun b vb => ?_
      rw [vacS_pair (fun ω h => ⟨true, hb ω h⟩) (fun ω h => ⟨false, ha ω h⟩) (by rw [wU']; exact valid_alphabet_of_old oldU' vb)]
      ring
    show _ = sumOver (𝕋).old.dim (baseWord X (fb.toList ++ fa.toList)) (fun b =>
        (c⁻¹ * sumOver (𝕋).alphabet.dim Q (fun z => sumOver (𝕋).alphabet.dim
          (E.vacW oR ++ E.vacW oL) (fun u => G (z ++ u) (b ++ (l.drop R.length).reverse) *
            J (z.reverse ++ l.take R.length) u))) * baseState X (fb.toList ++ fa.toList) b)
    beta_reduce
    rw [rhs, rot, lhs, ← mul_assoc, inv_mul_cancel₀ hc, one_mul]

/-- **The rotation of a base-vector form is a base-vector form** (the paragraph "Boxes" of the proof of
Lemma 14.23): for a form on `P R`, with `P` a string of wires running from the source `1` to the source `1` (as every
wire type of the wire system does, law (W3) in Step 7 of the proof of Lemma 14.15), the vector read on `R P` is a
form; its vacua are those of the form carried across `P^∨` by the inverse transports, its map the snake of `P` with
the two inverse transports, divided by their constants. -/
theorem IsBaseVectorForm.rotate {P R : Word} (oldP : ∀ a ∈ P, a.1 ∈ (𝕋).oldLetters)
    (basedP : PathChain (𝕋).letterPath 1 P) (oldR : ∀ a ∈ R, a.1 ∈ (𝕋).oldLetters)
    {φ : List ℕ → (routeLetters X).K.K} (h : IsBaseVectorForm X (P ++ R) φ) :
    IsBaseVectorForm X (R ++ P) fun l => φ (l.drop R.length ++ l.take R.length) := by
  classical
  obtain ⟨oR, oL, J, hR, hL, nat, val⟩ := h
  set E := routeExtraction X
  obtain ⟨ws₀, addr, hws⟩ := exists_program [P]
  have hr := hws P (by simp)
  have fits := E.fuseFits_more (ws := ws₀) (rs := [addr P]) (rows := [])
    (by intro r hr'; rw [List.mem_singleton] at hr'; rw [hr', hr.2]; exact ⟨hr.1, oldP, basedP⟩)
    (by simp)
  have hc : (addr P, true) ∈ fuseEntries ws₀.length E.vacLetters [addr P] := by simp [fuseEntries]
  have hx : E.fuseCrossAddr ws₀ E.vacLetters [addr P] [] (addr P, true) ∈ E.fuseCross ws₀ E.vacLetters [addr P] [] :=
    List.mem_map_of_mem hc
  have hxw : (ws₀ ++ E.fuseMore ws₀ E.vacLetters [addr P] []).word
      (E.fuseCrossAddr ws₀ E.vacLetters [addr P] [] (addr P, true)) = WordNode.dualWord P := by
    rw [E.word_fuseCrossAddr (by simpa using hr.1) (by simp) hc]
    simp [portWord, WordProgram.word_append _ _ hr.1, hr.2]
  have hb : (𝕋).FactorOK true oR := fun ω e => hR ω (Option.mem_def.mpr e)
  have ha : (𝕋).FactorOK false oL := fun ω e => hL ω (Option.mem_def.mpr e)
  obtain ⟨oldQ, basedQ⟩ := fits.crossOld _ hx
  have hb' := E.factorOK_crossF hb oldQ basedQ
  have ha' := E.factorOK_crossF ha oldQ basedQ
  have f := IsBaseVectorForm.rotate_of_carry hxw oldP oldR hR hL (fun ω h => hb' ω (Option.mem_def.mp h))
    (fun ω h => ha' ω (Option.mem_def.mp h)) nat
    (mul_ne_zero (E.tauScale_ne_zero _ oR) (E.tauScale_ne_zero _ oL))
    (E.carries_pairTransE fits hx hb ha) (E.ndn_pairTransE fits hx hb ha).2
  obtain ⟨oR', oL', J', hR', hL', nat', val'⟩ := f
  refine ⟨oR', oL', J', hR', hL', nat', fun l vl => ?_⟩
  rw [← val' l vl]
  exact val _ (List.rel_append vl.drop_append vl.take_append)

/-- **The boxes are closed under rotation** (Lemma 14.13, the operations on boxes; the paragraph "Boxes" of the proof
of Lemma 14.23): a box on `P R` read on `R P` is a box, for strings `P` and `R` of wires, `P` running from the source
`1` to the source `1` (law (W3) of the wire system, Step 6 of the proof of Lemma 14.13, Lemma 14.19). -/
theorem IsBox.rotate {P R : Word} (oldP : ∀ a ∈ P, a.1 ∈ (𝕋).oldLetters)
    (basedP : PathChain (𝕋).letterPath 1 P) (oldR : ∀ a ∈ R, a.1 ∈ (𝕋).oldLetters)
    {ψ : List ℕ → (routeLetters X).K.K} (h : IsBox X (P ++ R) ψ) :
    IsBox X (R ++ P) fun l => ψ (l.drop R.length ++ l.take R.length) := by
  obtain ⟨forms, hf, hψ⟩ := h
  refine ⟨forms.map fun φ l => φ (l.drop R.length ++ l.take R.length), ?_, fun l vl => ?_⟩
  · intro φ' hφ'
    obtain ⟨φ, hφ, rfl⟩ := List.mem_map.mp hφ'
    exact (hf φ hφ).rotate oldP basedP oldR
  · show ψ _ = _
    rw [hψ _ (List.rel_append vl.drop_append vl.take_append), List.map_map]
    rfl

end Route

end SymPlGH.Paper.WireSystemRoute
