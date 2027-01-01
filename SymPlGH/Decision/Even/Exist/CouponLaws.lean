module

public import SymPlGH.Decision.Even.Exist.CouponNF
public import SymPlGH.Decision.Even.Exist.CertFrameOK

/-!
# The laws of the coupons of an even certificate from the entrance coupons of the replay table

Theorem 42.1, test 1, Theorem 42.2 (the construction at FRT) and Section 42, with Lemmas 14.13 and 14.20 and
Section 14. The coupons of the certificate are the owners of the entrance coupons
of the replay table (`EntranceCoupons`), each read in the normal form `J (ω_B ⊗ ω_A)` (`CouponNF`), on the whole letters
of the strings and of the input words of the field decoders:

* the junction of grade `j` is the owner `jn s j` on `W_j W̄_1 W̄_(p(j))`; contracted with the class vectors of grade
  `j` it gives the product of those of grades `1` and `p(j)` (`EntranceCoupons.jnValue`), the gauges absorbed into the
  class vectors because `γ^j = γ^(1 + p(j))`, `γ^N = 1`;
* a vertex coupon is a normalized vertex state `vnode s n` on `W̄_g Z̄`, scaled; contracted with its field decoder it
  gives `f(a) γ(a)^g v_(C(a))^(-g)` (`EntranceCoupons.vertexValue`), and the scaled normalized field is the field of a
  pair of the cyclic datum at the replica colours (`VnFill.link`);
* the edge coupon is the owner `edge` on `W_R W_L` divided by its constant, the slot of the edge of the entrance.

Then the certificate has the laws of the coupons (`cpnLaws_of_fill`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Even.Exist

open SymPlGH.Decision.Compile SymPlGH.Decision.Compile.Bal SymPlGH.Decision.Even.Cert
open SymPlGH.Record.Direct SymPlGH.TwoSorted SymPlGH.NativeOwner SymPlGH.Decision.Branch
open scoped BigOperators

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T}
  {C : D.RightEntranceCarriers DR.control period phasePeriod}

variable {E : EvenTableLetters D DL DR C} {St : Bool → Type} {Cat : Type} [∀ s, Fintype (St s)] [Fintype Cat]
  {I : EvenTableInputs E St Cat} {FD : I.FieldDecoderSquares} {typing : RouteTyping}
  {block : ℕ → ℕ → D.presentation.field.K} {field : Bool → ℕ → ℕ → D.presentation.field.K}

/-- **A coupon of the certificate holds an owner of the replay table in normal form**, scaled by `κ`: its word is
listed and expands to the word of the owner, its one term is the term of the owner, its column is the owner and its map
the map of the owner. -/
structure NFFill (vacOf : ∀ s, TableBank DL DR s → Letter × ℕ) (wl : ℕ → Word) (s : Shape) (lay : EvenLayout)
    (R : EvenRoles) (A : ℕ → FM) (ws : WordProgram) (r : Expr) (P : Word) (κ : ℂ) (cp : NFCoupon) : Prop where
  letters : ∀ a ∈ cp.1, a.1 < R.letters.length
  word : expandW wl cp.1 = P
  slot : ∃ Jslot, cp.2.2 = [nfTerm (E := E) St Cat vacOf ws r Jslot] ∧
    ∀ a < wdim R cp.1, ∀ c < wdim R (termWord (nfTerm (E := E) St Cat vacOf ws r Jslot)),
      (evenAug s lay).mat A Jslot a c = nfJ I FD typing ws r κ (expandI E.dim wl cp.1 (unflat (dimsOf R.dim cp.1) a))
        (expandI E.dim wl (termWord (nfTerm (E := E) St Cat vacOf ws r Jslot))
          (unflat (dimsOf R.dim (termWord (nfTerm (E := E) St Cat vacOf ws r Jslot))) c))
  col : ∀ a < wdim R cp.1, (evenAug s lay).mat A cp.2.1 a 0 = κ * E.K.complexEmbedding
    (r.eval (I.replayTable FD typing).alphabet ws (expandI E.dim wl cp.1 (unflat (dimsOf R.dim cp.1) a)) [])

variable {s : Shape} {lay : EvenLayout} {A : ℕ → FM} {R : EvenRoles} {wl : ℕ → Word}
  {vacOf : ∀ s, TableBank DL DR s → Letter × ℕ}

/-- **The laws of one coupon in normal form**: its map is natural for both strands and its column is the map
contracted with the vacuum columns. -/
theorem nfFill_laws (W : WholeFill E wl s lay R A) (V : VacFill E vacOf wl s lay R A) {ws : WordProgram} {r : Expr}
    {P : Word} (hty : RecipeTyped ws r P) (hnf : (I.replayTable FD typing).OwnerNormalForm ws r) {κ : ℂ}
    {cp : NFCoupon} (F : NFFill (I := I) (FD := FD) (typing := typing) vacOf wl s lay R A ws r P κ cp) :
    (∀ t ∈ cp.2.2, ∀ sh, IsNaturalMap R.dim lay.P (passR s lay A R sh) (termWord t) cp.1
      (fun y x => (evenAug s lay).mat A t.1 (flatOf (dimsOf R.dim cp.1) y) (flatOf (dimsOf R.dim (termWord t)) x))) ∧
    ∀ a < wdim R cp.1, (evenAug s lay).mat A cp.2.1 a 0 =
      (cp.2.2.map fun t => ∑ c ∈ Finset.range (vacDim R.dim t.2.1 * vacDim R.dim t.2.2),
        (evenAug s lay).mat A t.1 a c * fkron (vacDim R.dim t.2.1) 1 (vacDim R.dim t.2.2) 1
          (vacM ((evenAug s lay).mat A) t.2.1) (vacM ((evenAug s lay).mat A) t.2.2) c 0).sum := by
  obtain ⟨Jslot, hterm, hJ⟩ := F.slot
  refine ⟨fun t ht sh => ?_, fun a ha => ?_⟩
  · rw [hterm, List.mem_singleton] at ht
    subst ht
    exact nf_nat W V hty hnf κ F.letters F.word hJ sh
  · rw [hterm, List.map_singleton, List.sum_singleton]
    exact nf_dec W V hty hnf κ F.col hJ a ha

/-! ### The fill of the coupons -/

variable (I FD typing) in
/-- **The fill of one vertex coupon** (Section 14): the normalized vertex state `nv` of the shore, of the grade
of the coupon, scaled by `μ`; the field decoder of the state on the dual whole letter `xz` of its input word; the vertex
constants one; and the scaled normalized field is the field of the pair of the coupon at the replica colours. -/
structure VnFill (ent : EntranceCoupons (I.replayTable FD typing) E.ι block field)
    (vacOf : ∀ s, TableBank DL DR s → Letter × ℕ) (wl : ℕ → Word) (xs : Bool → ℕ → ℕ) (s : Shape) (lay : EvenLayout)
    (R : EvenRoles) (Ent : EntRoles) (A : ℕ → FM) (d : CycCode) (sh : Bool) (v : VnRole) (nv xz : ℕ) (μ : ℂ) :
    Prop where
  state : nv < ent.fieldCount sh ∧ ent.grade sh nv = v.2.2.1
  letter : xz < R.letters.length ∧ wl xz = ent.zword sh nv
  dec : (vnDec R v).2.2.1 = [(xz, true)] ∧ (vnDec R v).2.1 = sh
  decCol : ∀ x < lay.P, ∀ e < R.dim xz, (evenAug s lay).mat A (vnDec R v).2.2.2 x e =
    E.K.complexEmbedding ((I.replayTable FD typing).alphabet.coupon (ent.dec sh nv) []
      (ent.zword sh nv ++ [((I.replayTable FD typing).L.strand sh, false)])
      (unflat (dimsOf E.dim (ent.zword sh nv)) e ++ [x]) [])
  word : v.1.1 = [(xs sh v.2.2.1, true), (xz, true)]
  nf : NFFill (I := I) (FD := FD) (typing := typing) vacOf wl s lay R A ent.fixedWords (ent.vnode sh nv)
    (WordNode.dualWord (ent.str sh (ent.grade sh nv)) ++ WordNode.dualWord (ent.zword sh nv)) μ v.1
  const : (evenAug s lay).mat A v.2.2.2.1 0 0 = 1 ∧ (evenAug s lay).mat A v.2.2.2.2.1 0 0 = 1
  pair : v.2.2.2.2.2 < (shorePairs d sh).length
  link : ∀ a < lay.P, μ * E.K.complexEmbedding (E.ι (ent.vconst sh nv)) * E.K.complexEmbedding (E.ι (field sh nv a)) =
    (replicaPat d.2.2.1 ((shorePairs d sh).getD v.2.2.2.2.2 (0, [])).2 a).elim 0
      fun e => (evenAug s lay).mat A Ent.zslot 0 0 ^ e

variable (I FD typing) in
/-- **The fill of the coupons of an even certificate from the entrance coupons** (Theorem 42.1): the junctions
of grade `j` hold the owners `jn s j` on `W_j W̄_1 W̄_(p(j))`, the vertex coupons hold scaled normalized
vertex states with their field decoders and cover every pair of the cyclic datum at every grade of its
residue, the edge coupon holds the owner `edge` divided by its constant in the edge slot of the entrance, and
the grade modulus of the datum divides `2N`. -/
structure CpnFill (ent : EntranceCoupons (I.replayTable FD typing) E.ι block field)
    (vacOf : ∀ s, TableBank DL DR s → Letter × ℕ) (wl : ℕ → Word) (xs : Bool → ℕ → ℕ) (s : Shape) (lay : EvenLayout)
    (R : EvenRoles) (Ent : EntRoles) (Cp : CpnRoles) (A : ℕ → FM) (d : CycCode) : Prop where
  jnsLen : ∀ sh, (Cp.jns sh).length = lay.N
  jn : ∀ sh j, 1 ≤ j → j ≤ lay.N →
    (Cp.jn sh j).1 = [(xs sh j, false), (xs sh 1, true), (xs sh (predGrade lay.N j), true)] ∧
    NFFill (I := I) (FD := FD) (typing := typing) vacOf wl s lay R A ent.fixedWords (ent.jn sh j)
      (ent.str sh j ++ (WordNode.dualWord (ent.str sh 1) ++ WordNode.dualWord (ent.str sh (predGrade ent.N j)))) 1
      (Cp.jn sh j)
  vn : ∀ sh, ∀ n < (Cp.vns sh).length, ∃ nv xz μ,
    VnFill I FD typing ent vacOf wl xs s lay R Ent A d sh ((Cp.vns sh).getD n default) nv xz μ
  cover : ∀ sh, ∀ p < (shorePairs d sh).length, patZero ((shorePairs d sh).getD p (0, [])).2 = false →
    ∀ g, 1 ≤ g → g ≤ lay.N → 2 * g % d.2.1 = ((shorePairs d sh).getD p (0, [])).1 % d.2.1 →
      ∃ v ∈ Cp.vns sh, v.2.2.2.2.2 = p ∧ v.2.2.1 = g
  modDvd : d.2.1 ∣ 2 * lay.N
  edge : Cp.edgeNF.1 = [(xs true 1, false), (xs false 1, false)] ∧ Cp.edgeNF.2.1 = Ent.edge ∧
    NFFill (I := I) (FD := FD) (typing := typing) vacOf wl s lay R A ent.fixedWords ent.edge
      (ent.str true 1 ++ ent.str false 1) (E.K.complexEmbedding (E.ι ent.econst))⁻¹ Cp.edgeNF

/-! ### The values of the coupons -/

variable {Ent : EntRoles} {Cp : CpnRoles} {d : CycCode}
  {ent : EntranceCoupons (I.replayTable FD typing) E.ι block field} {xs : Bool → ℕ → ℕ}

/-- The predecessor grade of a grade between one and `N` is again between one and `N`. -/
alias predGrade_bounds := SymPlGH.Decision.Even.Exist.CertFrame.predGrade_le

/-- **The gauges are absorbed into the class vectors of the junctions**: `γ^j = γ · γ^(p(j))` since `γ^N = 1`. -/
theorem gauge_pred {K : Type} [Monoid K] {N j : ℕ} (g : K) (hg : g ^ N = 1) (h1 : 1 ≤ j) :
    g ^ j = g ^ 1 * g ^ predGrade N j := by
  unfold predGrade
  split_ifs with h
  · subst h
    rw [hg, mul_one]
  · rw [← pow_add]
    congr 1
    omega

/-- Expanding the index of a three-letter word concatenates the whole indices of the letters. -/
theorem expandI_three {dimE : ℕ → ℕ} {x₁ x₂ x₃ : ℕ} (b₁ b₂ b₃ : Bool) (c e f : ℕ) :
    expandI dimE wl [(x₁, b₁), (x₂, b₂), (x₃, b₃)] [c, e, f] =
      wholeIdx dimE wl (x₁, b₁) c ++ (wholeIdx dimE wl (x₂, b₂) e ++ wholeIdx dimE wl (x₃, b₃) f) := by
  simp [expandI]

/-- Entries below the three dimensions form a valid assignment of a three-letter word. -/
theorem valid_three {dim : ℕ → ℕ} {a b c : Letter} {u v w : ℕ} (hu : u < dim a.1) (hv : v < dim b.1)
    (hw : w < dim c.1) : Valid dim [a, b, c] [u, v, w] :=
  List.Forall₂.cons hu (List.Forall₂.cons hv (List.Forall₂.cons hw List.Forall₂.nil))

/-- **The junction values** (Section 14): the junction of grade `j` contracted with the class vectors of
grade `j` is the product of the class vectors of grades `1` and `p(j)`. -/
theorem cpnFill_jn (W : WholeFill E wl s lay R A) (EF : EntFill I FD typing ent wl xs s lay R Ent A)
    (F : CpnFill I FD typing ent vacOf wl xs s lay R Ent Cp A d) (sh : Bool) (j : ℕ) (h1 : 1 ≤ j)
    (hj : j ≤ lay.N) (x : ℕ) (hx : x < lay.P) (w y'' : List ℕ) (vw : Valid R.dim (Ent.str sh 1).1 w)
    (vy'' : Valid R.dim (Ent.str sh (predGrade lay.N j)).1 y'') :
    sumOver R.dim (Ent.str sh j).1 (fun y => (evenAug s lay).mat A (Cp.jn sh j).2.1
        (flatOf (dimsOf R.dim (Cp.jn sh j).1) (y ++ (w.reverse ++ y''.reverse))) 0 *
      (evenAug s lay).mat A (Ent.str sh j).2.1 (flatOf (dimsOf R.dim (Ent.str sh j).1) y) x) =
    (evenAug s lay).mat A (Ent.str sh 1).2.1 (flatOf (dimsOf R.dim (Ent.str sh 1).1) w) x *
      (evenAug s lay).mat A (Ent.str sh (predGrade lay.N j)).2.1
        (flatOf (dimsOf R.dim (Ent.str sh (predGrade lay.N j)).1) y'') x := by
  have hN : 0 < lay.N := EF.N ▸ ent.N_pos
  have hP := W.P
  obtain ⟨hp1, hpN⟩ := predGrade_bounds hN h1 hj
  obtain ⟨wj, xj, wlj⟩ := EF.word sh j h1 hj
  obtain ⟨w1, x1, wl1⟩ := EF.word sh 1 le_rfl (by omega)
  obtain ⟨wp, xp, wlp⟩ := EF.word sh (predGrade lay.N j) hp1 hpN
  obtain ⟨hjw, hjnf⟩ := F.jn sh j h1 hj
  rw [w1] at vw ⊢
  rw [wp] at vy'' ⊢
  rw [wj]
  obtain ⟨e, rfl, he⟩ := valid_one_letter (M := (xs sh 1, false)) vw
  obtain ⟨f, rfl, hf⟩ := valid_one_letter (M := (xs sh (predGrade lay.N j), false)) vy''
  simp only [sumOver, List.reverse_singleton, flatOf_dims_single, List.cons_append, List.nil_append]
  set φ := E.K.complexEmbedding with hφ
  set uj := unflat (dimsOf E.dim (ent.str sh j)) with huj
  set u1 := unflat (dimsOf E.dim (ent.str sh 1)) with hu1
  set up := unflat (dimsOf E.dim (ent.str sh (predGrade lay.N j))) with hup
  -- the column of the junction at the three indices
  have hcol : ∀ c : Fin (R.dim (xs sh j)), (evenAug s lay).mat A (Cp.jn sh j).2.1
      (flatOf (dimsOf R.dim (Cp.jn sh j).1) [c.val, e, f]) 0 =
      φ ((ent.jn sh j).eval (I.replayTable FD typing).alphabet ent.fixedWords (uj c.val ++ ((u1 e).reverse ++
        (up f).reverse)) []) := by
    intro c
    have hv : Valid R.dim (Cp.jn sh j).1 [c.val, e, f] := by
      rw [hjw]
      exact valid_three (dim := R.dim) (a := (xs sh j, false)) (b := (xs sh 1, true))
        (c := (xs sh (predGrade lay.N j), true)) c.isLt he hf
    rw [hjnf.col _ (flat_lt_of_valid hv), unflat_flatOf (valid_forall₂ hv), hjw, expandI_three, one_mul]
    simp only [wholeIdx, Bool.false_eq_true, ite_false, ite_true, wlj, wl1, wlp, huj, hu1, hup]
    rfl
  rw [Finset.sum_congr rfl fun c _ => by rw [hcol c, EF.vec sh j h1 hj c.val c.isLt x hx]]
  rw [EF.vec sh 1 le_rfl (by omega) e he x hx, EF.vec sh (predGrade lay.N j) hp1 hpN f hf x hx]
  -- the junction value of the entrance coupons
  have hold : ∀ a ∈ ent.str sh j, a.1 ∈ E.oldLetters := ent.strOld sh j
  have v1 : Valid E.dim (ent.str sh 1) (u1 e) := by
    rw [hu1, ← wl1]; exact valid_unflat (lt_of_lt_of_eq he (W.dim _ x1))
  have vp : Valid E.dim (ent.str sh (predGrade lay.N j)) (up f) := by
    rw [hup, ← wlp]; exact valid_unflat (lt_of_lt_of_eq hf (W.dim _ xp))
  have hNe : predGrade lay.N j = predGrade ent.N j := by rw [EF.N]
  have ev := ent.jnValue sh j h1 (EF.N ▸ hj) x (show _ < q from hP ▸ hx) (u1 e) (up f)
    (valid_dim_congr (fun a ha => (replay_dim a.1 (ent.strOld sh 1 a ha)).symm) v1)
    (valid_dim_congr (fun a ha => (replay_dim a.1 (ent.strOld sh _ a ha)).symm) (hNe ▸ vp))
  rw [sumOver_dim_congr _ (replay_dim_word _ hold)] at ev
  have ev' := congrArg φ ev
  rw [map_sumOver] at ev'
  simp only [map_mul] at ev'
  rw [← hNe] at ev'
  have hs := sum_whole_cert W xj (fun y => φ ((ent.jn sh j).eval (I.replayTable FD typing).alphabet ent.fixedWords
    (y ++ ((u1 e).reverse ++ (up f).reverse)) []) * (φ (ent.gauge sh x) ^ j * φ (ent.vec sh j x y)))
  rw [wlj] at hs
  rw [hs]
  rw [sumOver_congr _ _ fun y _ => show φ ((ent.jn sh j).eval (I.replayTable FD typing).alphabet ent.fixedWords
      (y ++ ((u1 e).reverse ++ (up f).reverse)) []) * (φ (ent.gauge sh x) ^ j * φ (ent.vec sh j x y)) =
      φ (ent.gauge sh x) ^ j * (φ ((ent.jn sh j).eval (I.replayTable FD typing).alphabet ent.fixedWords
        (y ++ ((u1 e).reverse ++ (up f).reverse)) []) * φ (ent.vec sh j x y)) by ring]
  rw [sumOver_mul_left, ev']
  have hg : φ (ent.gauge sh x) ^ lay.N = 1 := by
    rw [← map_pow, EF.N, ent.gauge_pow sh x (show _ < q from hP ▸ hx), map_one]
  rw [gauge_pred (φ (ent.gauge sh x)) hg h1]
  ring

/-- An index pair within the dimensions of a two-letter word is valid. -/
theorem valid_two {dim : ℕ → ℕ} {a b : Letter} {u v : ℕ} (hu : u < dim a.1) (hv : v < dim b.1) :
    Valid dim [a, b] [u, v] :=
  List.Forall₂.cons hu (List.Forall₂.cons hv List.Forall₂.nil)

/-- **The vertex values** (Section 14): a vertex coupon contracted with its field decoder is the field of its
pair at the replica colour times the class vector of its grade. -/
theorem cpnFill_vn (W : WholeFill E wl s lay R A) (EF : EntFill I FD typing ent wl xs s lay R Ent A)
    (F : CpnFill I FD typing ent vacOf wl xs s lay R Ent Cp A d) (sh : Bool) (n : ℕ) (hn : n < (Cp.vns sh).length)
    (a : ℕ) (ha : a < lay.P) (t : List ℕ)
    (vt : Valid R.dim (Ent.str sh ((Cp.vns sh).getD n default).2.2.1).1 t) :
    sumOver R.dim (vnDec R ((Cp.vns sh).getD n default)).2.2.1 (fun z =>
      (evenAug s lay).mat A ((Cp.vns sh).getD n default).1.2.1
        (flatOf (dimsOf R.dim ((Cp.vns sh).getD n default).1.1) (t.reverse ++ z)) 0 *
      (evenAug s lay).mat A (vnDec R ((Cp.vns sh).getD n default)).2.2.2 a
        (flatOf (dimsOf R.dim (vnDec R ((Cp.vns sh).getD n default)).2.2.1) z)) =
    (replicaPat d.2.2.1 ((shorePairs d sh).getD ((Cp.vns sh).getD n default).2.2.2.2.2 (0, [])).2 a).elim 0
      fun e =>
      (evenAug s lay).mat A ((Cp.vns sh).getD n default).2.2.2.1 0 0 * ((evenAug s lay).mat A Ent.zslot 0 0 ^ e *
        ((evenAug s lay).mat A (Ent.gauge sh) a 0 ^ ((Cp.vns sh).getD n default).2.2.1 *
          (evenAug s lay).mat A (Ent.str sh ((Cp.vns sh).getD n default).2.2.1).2.1
            (flatOf (dimsOf R.dim (Ent.str sh ((Cp.vns sh).getD n default).2.2.1).1) t) a)) := by
  obtain ⟨nv, xz, μ, VF⟩ := F.vn sh n hn
  set v := (Cp.vns sh).getD n default with hv
  have hP := W.P
  obtain ⟨hnv, hg⟩ := VF.state
  have g1 : 1 ≤ v.2.2.1 := hg ▸ ent.grade_pos sh nv
  have gN : v.2.2.1 ≤ lay.N := EF.N ▸ hg ▸ ent.grade_le sh nv
  obtain ⟨wg, xg, wlg⟩ := EF.word sh v.2.2.1 g1 gN
  obtain ⟨xz1, wlz⟩ := VF.letter
  rw [wg] at vt
  obtain ⟨c, rfl, hc⟩ := valid_one_letter (M := (xs sh v.2.2.1, false)) vt
  rw [VF.dec.1, wg]
  simp only [sumOver, flatOf_dims_single, List.reverse_singleton, List.singleton_append]
  set φ := E.K.complexEmbedding with hφ
  set ug := unflat (dimsOf E.dim (ent.str sh v.2.2.1)) with hug
  set uz := unflat (dimsOf E.dim (ent.zword sh nv)) with huz
  have hcol : ∀ e : Fin (R.dim xz), (evenAug s lay).mat A v.1.2.1 (flatOf (dimsOf R.dim v.1.1) [c, e.val]) 0 =
      μ * φ ((ent.vnode sh nv).eval (I.replayTable FD typing).alphabet ent.fixedWords
        ((ug c).reverse ++ (uz e.val).reverse) []) := by
    intro e
    have hvv : Valid R.dim v.1.1 [c, e.val] := by
      rw [VF.word]
      exact valid_two (dim := R.dim) (a := (xs sh v.2.2.1, true)) (b := (xz, true)) hc e.isLt
    rw [VF.nf.col _ (flat_lt_of_valid hvv), unflat_flatOf (valid_forall₂ hvv), VF.word]
    simp only [expandI, wholeIdx, ite_true, wlg, wlz, List.append_nil, hug, huz]
    rfl
  rw [Finset.sum_congr rfl fun e _ => by rw [hcol e, VF.decCol a ha e.val e.isLt]]
  -- the vertex value of the entrance coupons
  have vtE : Valid E.dim (ent.str sh (ent.grade sh nv)) (ug c) := by
    rw [hug, hg, ← wlg]; exact valid_unflat (lt_of_lt_of_eq hc (W.dim _ xg))
  have hold : ∀ x ∈ ent.zword sh nv, x.1 ∈ E.oldLetters := ent.zOld sh nv
  have ev := ent.vertexValue sh nv hnv a (show _ < q from hP ▸ ha) (ug c)
    (valid_dim_congr (fun x hx => (replay_dim x.1 (ent.strOld sh _ x hx)).symm) vtE)
  rw [sumOver_dim_congr _ (replay_dim_word _ hold)] at ev
  have ev' := congrArg φ ev
  rw [map_sumOver] at ev'
  simp only [map_mul, map_pow] at ev'
  have hs := sum_whole_cert W xz1 (fun z => μ * φ ((ent.vnode sh nv).eval (I.replayTable FD typing).alphabet
      ent.fixedWords ((ug c).reverse ++ z.reverse) []) *
    φ ((I.replayTable FD typing).alphabet.coupon (ent.dec sh nv) []
      (ent.zword sh nv ++ [((I.replayTable FD typing).L.strand sh, false)]) (z ++ [a]) []))
  rw [wlz] at hs
  rw [hs]
  rw [sumOver_congr _ _ fun z _ => show μ * φ ((ent.vnode sh nv).eval (I.replayTable FD typing).alphabet
      ent.fixedWords ((ug c).reverse ++ z.reverse) []) *
    φ ((I.replayTable FD typing).alphabet.coupon (ent.dec sh nv) []
      (ent.zword sh nv ++ [((I.replayTable FD typing).L.strand sh, false)]) (z ++ [a]) []) =
    μ * (φ ((ent.vnode sh nv).eval (I.replayTable FD typing).alphabet ent.fixedWords ((ug c).reverse ++ z.reverse) []) *
      φ ((I.replayTable FD typing).alphabet.coupon (ent.dec sh nv) []
        (ent.zword sh nv ++ [((I.replayTable FD typing).L.strand sh, false)]) (z ++ [a]) [])) by ring]
  rw [sumOver_mul_left, ev', VF.const.1, EF.gauge sh a ha, one_pow, one_mul,
    EF.vec sh v.2.2.1 g1 gN c hc a ha]
  rw [show μ * (φ (E.ι (ent.vconst sh nv)) * φ (E.ι (field sh nv a)) * φ (ent.gauge sh a) ^ ent.grade sh nv *
      φ (ent.vec sh (ent.grade sh nv) a (ug c))) =
      (μ * φ (E.ι (ent.vconst sh nv)) * φ (E.ι (field sh nv a))) *
        (φ (ent.gauge sh a) ^ ent.grade sh nv * φ (ent.vec sh (ent.grade sh nv) a (ug c))) by ring,
    VF.link a ha, hg]
  rcases replicaPat d.2.2.1 ((shorePairs d sh).getD v.2.2.2.2.2 (0, [])).2 a with _ | e
  · simp
  · simp only [Option.elim]
    ring

/-! ### The laws of the coupons -/

/-- **Every coupon of the certificate holds a typed owner of the entrance in normal form**, whose recipe reads the word
program of the entrance and only old labels. -/
theorem cpnFill_owner {s : Shape} {lay : EvenLayout} {A : ℕ → FM} {R : EvenRoles} {wl : ℕ → Word}
    {vacOf : ∀ s, TableBank DL DR s → Letter × ℕ} {xs : Bool → ℕ → ℕ} {Ent : EntRoles} {Cp : CpnRoles} {d : CycCode}
    {ent : EntranceCoupons (I.replayTable FD typing) E.ι block field}
    (EF : EntFill I FD typing ent wl xs s lay R Ent A) (F : CpnFill I FD typing ent vacOf wl xs s lay R Ent Cp A d)
    (ty : EntranceTyped (I.replayTable FD typing) ent) :
    ∀ cp ∈ Cp.all, ∃ r P κ, r.Within ent.fixedWords.length ∧
      (∀ l ∈ r.labels, l ∈ (I.replayTable FD typing).oldLabels) ∧ RecipeTyped ent.fixedWords r P ∧
      (I.replayTable FD typing).OwnerNormalForm ent.fixedWords r ∧
      NFFill (I := I) (FD := FD) (typing := typing) vacOf wl s lay R A ent.fixedWords r P κ cp := by
  intro cp hcp
  simp only [CpnRoles.all, List.mem_append, List.mem_map, List.mem_singleton] at hcp
  have jnCase : ∀ sh, cp ∈ Cp.jns sh → ∃ r P κ, r.Within ent.fixedWords.length ∧
      (∀ l ∈ r.labels, l ∈ (I.replayTable FD typing).oldLabels) ∧ RecipeTyped ent.fixedWords r P ∧
      (I.replayTable FD typing).OwnerNormalForm ent.fixedWords r ∧
      NFFill (I := I) (FD := FD) (typing := typing) vacOf wl s lay R A ent.fixedWords r P κ cp := by
    intro sh h
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem h
    have hlen := F.jnsLen sh
    have e : Cp.jn sh (i + 1) = (Cp.jns sh)[i] := by
      simp only [CpnRoles.jn, Nat.add_sub_cancel]
      rw [List.getD_eq_getElem _ _ hi]
    have hj : i + 1 ≤ lay.N := by omega
    refine ⟨ent.jn sh (i + 1), _, 1, ent.jnWithin sh (i + 1), ent.jnLabels sh (i + 1),
      ty.jn sh (i + 1) (by omega) (EF.N ▸ hj), ent.jnNormal sh (i + 1), ?_⟩
    rw [← e]
    exact (F.jn sh (i + 1) (by omega) hj).2
  have vnCase : ∀ sh, ∀ v ∈ Cp.vns sh, ∃ r P κ, r.Within ent.fixedWords.length ∧
      (∀ l ∈ r.labels, l ∈ (I.replayTable FD typing).oldLabels) ∧ RecipeTyped ent.fixedWords r P ∧
      (I.replayTable FD typing).OwnerNormalForm ent.fixedWords r ∧
      NFFill (I := I) (FD := FD) (typing := typing) vacOf wl s lay R A ent.fixedWords r P κ v.1 := by
    intro sh v hv
    obtain ⟨n, hn, rfl⟩ := List.getElem_of_mem hv
    obtain ⟨nv, xz, μ, VF⟩ := F.vn sh n hn
    rw [List.getD_eq_getElem _ _ hn] at VF
    exact ⟨ent.vnode sh nv, _, μ, ent.vnodeWithin sh nv, ent.vnodeLabels sh nv, ty.vnode sh nv VF.state.1,
      ent.vnodeNormal sh nv, VF.nf⟩
  rcases hcp with (((h | h) | ⟨v, hv, rfl⟩) | ⟨v, hv, rfl⟩) | rfl
  · exact jnCase false h
  · exact jnCase true h
  · exact vnCase false v hv
  · exact vnCase true v hv
  · exact ⟨ent.edge, _, _, ent.edgeWithin, ent.edgeLabels, ty.edge, ent.edgeNormal, F.edge.2.2⟩

/-- Every coupon of the certificate holds a typed owner of the entrance in normal form. -/
theorem cpnFill_nf (EF : EntFill I FD typing ent wl xs s lay R Ent A)
    (F : CpnFill I FD typing ent vacOf wl xs s lay R Ent Cp A d) (ty : EntranceTyped (I.replayTable FD typing) ent) :
    ∀ cp ∈ Cp.all, ∃ r P κ, RecipeTyped ent.fixedWords r P ∧
      (I.replayTable FD typing).OwnerNormalForm ent.fixedWords r ∧
      NFFill (I := I) (FD := FD) (typing := typing) vacOf wl s lay R A ent.fixedWords r P κ cp := by
  intro cp hcp
  obtain ⟨r, P, κ, -, -, hty, hnf, hF⟩ := cpnFill_owner EF F ty cp hcp
  exact ⟨r, P, κ, hty, hnf, hF⟩

/-- **The laws of the coupons from the fill** (Theorem 42.1, Section 42 and Section 14). -/
theorem cpnLaws_of_fill (W : WholeFill E wl s lay R A) (V : VacFill E vacOf wl s lay R A)
    (ty : EntranceTyped (I.replayTable FD typing) ent) (EF : EntFill I FD typing ent wl xs s lay R Ent A)
    (F : CpnFill I FD typing ent vacOf wl xs s lay R Ent Cp A d) : CpnLaws s lay R Ent Cp A d where
  nat := fun cp hcp t ht sh => by
    obtain ⟨r, P, κ, hty, hnf, hF⟩ := cpnFill_nf EF F ty cp hcp
    exact (nfFill_laws W V hty hnf hF).1 t ht sh
  dec := fun cp hcp a ha => by
    obtain ⟨r, P, κ, hty, hnf, hF⟩ := cpnFill_nf EF F ty cp hcp
    exact (nfFill_laws W V hty hnf hF).2 a ha
  jnWord := fun sh j h1 hj => by
    have hN : 0 < lay.N := EF.N ▸ ent.N_pos
    obtain ⟨hp1, hpN⟩ := predGrade_bounds hN h1 hj
    rw [(F.jn sh j h1 hj).1, (EF.word sh j h1 hj).1, (EF.word sh 1 le_rfl (by omega)).1,
      (EF.word sh (predGrade lay.N j) hp1 hpN).1]
    simp [bentW]
  jn := cpnFill_jn W EF F
  vnPair := fun sh v hv => by
    obtain ⟨n, hn, rfl⟩ := List.getElem_of_mem hv
    obtain ⟨nv, xz, μ, VF⟩ := F.vn sh n hn
    rw [List.getD_eq_getElem _ _ hn] at VF
    exact VF.pair
  cover := F.cover
  vnShape := fun sh n hn => by
    obtain ⟨nv, xz, μ, VF⟩ := F.vn sh n hn
    obtain ⟨hnv, hg⟩ := VF.state
    have g1 : 1 ≤ ((Cp.vns sh).getD n default).2.2.1 := hg ▸ ent.grade_pos sh nv
    have gN : ((Cp.vns sh).getD n default).2.2.1 ≤ lay.N := EF.N ▸ hg ▸ ent.grade_le sh nv
    refine ⟨VF.dec.2, g1, gN, ?_, by rw [VF.const.1, VF.const.2, one_mul]⟩
    rw [VF.word, (EF.word sh _ g1 gN).1, VF.dec.1]
    simp [bentW]
  vn := cpnFill_vn W EF F
  edge := by
    have hN : 0 < lay.N := EF.N ▸ ent.N_pos
    refine ⟨?_, F.edge.2.1⟩
    rw [F.edge.1, (EF.word true 1 le_rfl (by omega)).1, (EF.word false 1 le_rfl (by omega)).1]
    rfl
  modDvd := F.modDvd

end SymPlGH.Decision.Even.Exist
