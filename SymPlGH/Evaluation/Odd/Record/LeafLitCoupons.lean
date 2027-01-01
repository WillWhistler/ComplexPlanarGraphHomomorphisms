module

public import SymPlGH.Evaluation.Odd.Record.LeafLitDatum
public import SymPlGH.Decision.Branch.CycDenote
public import SymPlGH.Decision.Branch.CycDenoteRight

/-!
# The coupons of the palette of the cyclic datum as palette states of the odd replica (Section 44)

Section 44 (the conjugate field coupons at the corresponding signed residues; the table is the adjoint of that effect,
so a closed internal placement reads `f`; on each shore the pairs `(j mod h₂, f_j)` are generated under addition of
tags and pointwise multiplication, including `(0,1)`), Section 41 (the tables of the synchronised power are
`R_λ(f)(x_1,…,x_d) = ∏_i σ_{λ_i}(f(x_i))`), Section 15 (a field of grade `g` is a state on the letter of current
`-g`).

At an outcome `P` of the reduction of Section 44 described by a certificate `w` with cyclic datum `cc`:

* `cycOf_shores`: the modulus of the grades and the pairs of the two shores of the datum are those of the code;
* `frameLeft_spec`, `frameRight_spec`: a pair of a shore of the code is read by a field of the frame (Section 44) up
  to a nonzero constant, at the grade of the pair;
* `repTable_oddColour`: the replicated table of a field of the frame at the literal colours is the product over the
  digits of the powers `λ_i` of its values;
* `coupon_mem_oddGens`: a coupon of the palette of the datum comes from a pair of its shore at a congruent charge;
* `oddGenState_coupon`: **every coupon of the palette of the datum has its palette state** on the local palette of the
  odd replica: the state of the replicated field, of the grade of the coupon, read through `oddColour`, when the
  coupons read the replicated values of their patterns.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.TwoSorted SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Word SymPlGH.Evaluation.Odd
  SymPlGH.Evaluation.Odd.Typed
open SymPlGH.Decision.Compile SymPlGH.Decision.Diagram SymPlGH.Decision.Compile.Bal.OddPal
  SymPlGH.Decision.Compile.Bal.OddCol SymPlGH.Decision.Branch SymPlGH.Decision.ReplicaDatum
open SymPlGH.Decision.Arithmetic (sortedLam sortedWeight)
open PlanarCounting.Statement (ExactFieldPresentation)

/-! ### The shores of the cyclic datum of a certificate -/

section Code

variable {l r : ℕ} {F : ExactFieldPresentation} {B : Fin l → Fin r → F.K} {P : PrimaryData F B} {w : PrimCert}

/-- **The shores of the cyclic datum of a certificate are those of the code**: the modulus of the grades and the
pairs of the two shores. -/
theorem cycOf_shores {c : SymPlGH.Decision.Run.SheetCode} {cc' : CycCode} (hcc : cycOf c w = some cc') :
    cc'.2.1 = gradeMod w.couponExponent w.period w.t ∧ cc'.2.2.2.2.1 = codeLeft w ∧
      cc'.2.2.2.2.2.1 = codeRight w := by
  simp only [cycOf, Option.some.injEq] at hcc
  subst hcc
  exact ⟨rfl, rfl, rfl⟩

/-- **A pair of the left shore of the code is read by a field of the frame** (Section 44) up to a nonzero constant, at
the grade of the pair. -/
theorem frameLeft_spec (h : CertMatches w P) {p : ℕ × Pat} (hp : p ∈ codeLeft w) :
    ∃ C : F.K, C ≠ 0 ∧ ∃ μ : Fin P.frame.presentation.leftFields.length,
      (∀ x : Fin P.n, F.complexEmbedding (P.frame.presentation.leftFields.get μ x) =
        F.complexEmbedding C * patVal (zetaTwo P.t) p.2 x.val) ∧
      P.frame.residuePalette.left_grade μ % Nat.gcd P.D.gradeOrder (2 ^ P.t) = p.1 := by
  obtain ⟨C, hC, μ, hv, hg⟩ := codeLeft_spec h hp
  obtain ⟨μ', rfl⟩ := (coefficientLeftLabel P.cyclic.embed.toRingHom).surjective μ
  refine ⟨C, hC, μ', fun x => ?_, ?_⟩
  · exact (cyc_embed P _).symm.trans
      ((congrArg P.cycPres.field.complexEmbedding (cycLeft_get P μ' x)).symm.trans (hv x))
  · rw [← hg, cycLeft_grade, frameLeft_order, Nat.gcd_assoc, Nat.gcd_self]

/-- **A pair of the right shore of the code is read by a field of the frame** (Section 44) up to a nonzero constant,
at the grade of the pair. -/
theorem frameRight_spec (h : CertMatches w P) {p : ℕ × Pat} (hp : p ∈ codeRight w) :
    ∃ C : F.K, C ≠ 0 ∧ ∃ μ : Fin P.frame.presentation.rightFields.length,
      (∀ x : Fin P.n, F.complexEmbedding (P.frame.presentation.rightFields.get μ x) =
        F.complexEmbedding C * patVal (zetaTwo P.t) p.2 x.val) ∧
      P.frame.residuePalette.right_grade μ % Nat.gcd P.D.gradeOrder (2 ^ P.t) = p.1 := by
  obtain ⟨C, hC, μ, hv, hg⟩ := codeRight_spec h hp
  obtain ⟨μ', rfl⟩ := (coefficientRightLabel P.cyclic.embed.toRingHom).surjective μ
  refine ⟨C, hC, μ', fun x => ?_, ?_⟩
  · exact (cyc_embed P _).symm.trans
      ((congrArg P.cycPres.field.complexEmbedding (cycRight_get P μ' x)).symm.trans (hv x))
  · rw [← hg, cycRight_grade, frameRight_order, Nat.gcd_assoc, Nat.gcd_self]

end Code

/-! ### The coupons of the palette of the datum -/

/-- A coupon among the shore coupons is on the given side and has the pattern and the residue of one of the listed
pairs. -/
theorem coupon_mem_shoreCoupons {s s' : Bool} {g h u : ℕ} {f : Pat} {L : List (ℕ × Pat)}
    (hm : OGen.coupon s u f ∈ shoreCoupons s' g h L) : s' = s ∧ ∃ p ∈ L, p.2 = f ∧ u % g = p.1 % g := by
  obtain ⟨p, hp, hm⟩ := List.mem_flatMap.mp hm
  obtain ⟨u', hu', he⟩ := List.mem_map.mp hm
  injection he with h1 h2 h3
  subst h1 h2
  exact ⟨rfl, p, hp, h3, of_decide_eq_true (List.mem_filter.mp hu').2⟩

/-- **A coupon of the palette of the datum comes from a pair of its shore** at a charge congruent to the tag of the
pair modulo the modulus of the grades. -/
theorem coupon_mem_oddGens {cc : CycCode} {s : Bool} {u : ℕ} {f : Pat} (hm : OGen.coupon s u f ∈ oddGens cc) :
    ∃ p ∈ (if s then cc.2.2.2.2.2.1 else cc.2.2.2.2.1), p.2 = f ∧ u % cc.2.1 = p.1 % cc.2.1 := by
  simp only [oddGens, List.mem_append] at hm
  rcases hm with ((((hm | hm) | hm) | hm) | hm) | hm
  · simp at hm
  · simp at hm
  · simp at hm
  · obtain ⟨rfl, hp⟩ := coupon_mem_shoreCoupons hm
    exact hp
  · obtain ⟨rfl, hp⟩ := coupon_mem_shoreCoupons hm
    exact hp
  · simp at hm

section Letters

variable {q : ℕ} {P₀ : Presentation q q} {R : ResiduePalette P₀} {N : ℕ} [NeZero N]
  {hL : R.leftOrder ∣ N} {hR : R.rightOrder ∣ N}

/-- The record letters of the sorts of a coupon are the single letter of the negated charge current at its grade. -/
theorem zsorts_coupon_letters (s : Bool) (u : ℕ) (f : Pat) :
    ((OGen.coupon s u f).zsorts N).map (oddSortLetter R N hL hR) =
      [(s, -chargeCurrent R N hL hR s (u : ZMod N))] := by
  simp only [OGen.zsorts, OGen.sorts, List.map_cons, List.map_nil]
  rw [oddSortLetter_sub_mod]

end Letters

/-! ### The coupon states of the odd replica -/

section Coupons

variable {l r : ℕ} {F : ExactFieldPresentation} {B : Fin l → Fin r → F.K} {P : PrimaryData F B} {w : PrimCert}
  {c : SymPlGH.Decision.Run.SheetCode} {cc : CycCode} [NeZero cc.2.2.1]

local notation "Rl" => FramedCyclicPresentation.localPalette (oddReplicaFrame P) (2 ^ P.t)

/-- **The replicated table of a field of the frame** (Section 44) at the literal colours: the product over the digits
of the `λ_i`-th powers of its values (Section 41). -/
theorem repTable_oddColour (hn : cc.2.2.1 = P.n) (g : Fin P.n → P.frame.presentation.field.K) (a : litC cc) :
    (P.cyclic.rootField 4).complexEmbedding
        (repTableBy (P.cyclic.rootDigits oddLam oddLam_ne) g (oddColour hn a)) =
      ∏ i : Fin 4, F.complexEmbedding (g (Fin.cast hn (a i))) ^ sortedLam i := by
  show (P.cyclic.rootField 4).complexEmbedding (∏ i, (P.cyclic.rootDigits oddLam oddLam_ne i)
    (g (digits P.n 4 (oddColour hn a) i))) = _
  rw [map_prod]
  conv_lhs => rw [← Equiv.prod_comp Fin.revPerm]
  refine Finset.prod_congr rfl fun i _ => ?_
  refine (P.cyclic.rootDigits_read oddLam oddLam_ne (Fin.revPerm i) _).trans ?_
  show F.complexEmbedding (g (digits P.n 4 (oddColour hn a) (Fin.revPerm i))) ^ sortedLam (Fin.rev (Fin.revPerm i)) =
    _
  rw [digits_oddColour, Fin.revPerm_apply, Fin.rev_rev]

/-- The replicated values of a field read by `C` times a pattern: `(∏_i C^{λ_i})` times the replicated pattern. -/
theorem repTable_pattern (hw : CertMatches w P) (hcc : cycOf c w = some cc)
    (g : Fin P.n → P.frame.presentation.field.K) {C : F.K} {f : Pat}
    (hv : ∀ x : Fin P.n, F.complexEmbedding (g x) = F.complexEmbedding C * patVal (zetaTwo P.t) f x.val)
    (a : litC cc) :
    (P.cyclic.rootField 4).complexEmbedding
        (repTableBy (P.cyclic.rootDigits oddLam oddLam_ne) g (oddColour (cc_n_eq hw hcc) a)) =
      (∏ i : Fin 4, F.complexEmbedding C ^ sortedLam i) * repPat cc (repDeg cc) f a := by
  rw [repTable_oddColour]
  simp only [hv, mul_pow, Finset.prod_mul_distrib]
  refine congrArg ((∏ i : Fin 4, F.complexEmbedding C ^ sortedLam i) * ·) ?_
  unfold repPat
  rw [cc_t_eq hw hcc]
  rfl

/-- The left order of the local palette is the greatest common divisor of the grade order and `2 ^ t`. -/
theorem localLeftOrder_eq : (Rl).leftOrder = Nat.gcd P.D.gradeOrder (2 ^ P.t) := by
  show (P.frame.replicaBy (P.cyclic.rootDigits oddLam oddLam_ne)).residuePalette.leftOrder.gcd (2 ^ P.t) = _
  rw [show (P.frame.replicaBy (P.cyclic.rootDigits oddLam oddLam_ne)).residuePalette.leftOrder =
    P.frame.residuePalette.leftOrder from rfl, frameLeft_order, Nat.gcd_assoc, Nat.gcd_self]

/-- The right order of the local palette is the greatest common divisor of the grade order and `2 ^ t`. -/
theorem localRightOrder_eq : (Rl).rightOrder = Nat.gcd P.D.gradeOrder (2 ^ P.t) := by
  show (P.frame.replicaBy (P.cyclic.rootDigits oddLam oddLam_ne)).residuePalette.rightOrder.gcd (2 ^ P.t) = _
  rw [show (P.frame.replicaBy (P.cyclic.rootDigits oddLam oddLam_ne)).residuePalette.rightOrder =
    P.frame.residuePalette.rightOrder from rfl, frameRight_order, Nat.gcd_assoc, Nat.gcd_self]

/-- **A coupon of the left shore of the palette of the datum has its palette state** on the local palette of the odd
replica: the state of the replicated field of its grade (Sections 15 and 44). -/
theorem oddGenState_couponLeft (hw : CertMatches w P) (hcc : cycOf c w = some cc) {u : ℕ} {p : ℕ × Pat}
    (hp : p ∈ codeLeft w) (hu : u % cc.2.1 = p.1 % cc.2.1)
    (hvc : ∀ a, ogState cc (repDeg cc) (OGen.coupon false u p.2) [a] = repPat cc (repDeg cc) p.2 a) :
    OddGenState (frameEmb (oddReplicaFrame P)) cc (oddLeft_dvd hw hcc) (oddRight_dvd hw hcc)
      (oddColour (cc_n_eq hw hcc)) (OGen.coupon false u p.2) := by
  obtain ⟨C, hC, μ', hv, hg⟩ := frameLeft_spec hw hp
  obtain ⟨μ, hμg, hμv⟩ := P.frame.exists_replicaByLeftLabel (P.cyclic.rootDigits oddLam oddLam_ne) μ'
  rw [(cycOf_shores hcc).1, gradeMod_eq hw] at hu
  have hcur : (-chargeCurrent (Rl) (2 ^ (cc.1 + 1)) (oddLeft_dvd hw hcc) (oddRight_dvd hw hcc) false
      (u : ZMod (2 ^ (cc.1 + 1)))).1 = -((Rl).left_grade μ : ZMod (Rl).leftOrder) := by
    rw [Prod.fst_neg, neg_inj]
    show ZMod.castHom (oddLeft_dvd hw hcc) (ZMod (Rl).leftOrder) (u : ZMod (2 ^ (cc.1 + 1))) = _
    rw [map_natCast, ZMod.natCast_eq_natCast_iff']
    show u % (Rl).leftOrder =
      ((P.frame.replicaBy (P.cyclic.rootDigits oddLam oddLam_ne)).residuePalette.left_grade μ %
        (Rl).leftOrder) % (Rl).leftOrder
    rw [Nat.mod_mod, hμg, localLeftOrder_eq, hu, ← hg, Nat.mod_mod]
  refine RowState.of_eq (zsorts_coupon_letters false u p.2).symm rfl
    ⟨_, ∏ i : Fin 4, F.complexEmbedding C ^ sortedLam i,
      Finset.prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ ((map_ne_zero F.complexEmbedding).mpr hC),
      (isPaletteMap_leftLabel (R := Rl) μ hcur).closeOut, fun z => ?_⟩
  obtain ⟨y, ⟨⟩⟩ := z
  obtain ⟨a, rfl⟩ := (oddColour (cc_n_eq hw hcc)).surjective y
  show frameEmb (oddReplicaFrame P)
      ((oddReplicaFrame P).presentation.leftFields.get μ (oddColour (cc_n_eq hw hcc) a)) =
    _ * ogState cc (repDeg cc) (OGen.coupon false u p.2)
      [(oddColour (cc_n_eq hw hcc)).symm (oddColour (cc_n_eq hw hcc) a)]
  rw [Equiv.symm_apply_apply, hvc]
  exact (congrArg (fun t => frameEmb (oddReplicaFrame P) (t (oddColour (cc_n_eq hw hcc) a))) hμv).trans
    (repTable_pattern hw hcc _ hv a)

/-- **A coupon of the right shore of the palette of the datum has its palette state** on the local palette of the odd
replica: the state of the replicated field of its grade (Sections 15 and 44). -/
theorem oddGenState_couponRight (hw : CertMatches w P) (hcc : cycOf c w = some cc) {u : ℕ} {p : ℕ × Pat}
    (hp : p ∈ codeRight w) (hu : u % cc.2.1 = p.1 % cc.2.1)
    (hvc : ∀ a, ogState cc (repDeg cc) (OGen.coupon true u p.2) [a] = repPat cc (repDeg cc) p.2 a) :
    OddGenState (frameEmb (oddReplicaFrame P)) cc (oddLeft_dvd hw hcc) (oddRight_dvd hw hcc)
      (oddColour (cc_n_eq hw hcc)) (OGen.coupon true u p.2) := by
  obtain ⟨C, hC, μ', hv, hg⟩ := frameRight_spec hw hp
  obtain ⟨μ, hμg, hμv⟩ := P.frame.exists_replicaByRightLabel (P.cyclic.rootDigits oddLam oddLam_ne) μ'
  rw [(cycOf_shores hcc).1, gradeMod_eq hw] at hu
  have hcur : (-chargeCurrent (Rl) (2 ^ (cc.1 + 1)) (oddLeft_dvd hw hcc) (oddRight_dvd hw hcc) true
      (u : ZMod (2 ^ (cc.1 + 1)))).2 = -((Rl).right_grade μ : ZMod (Rl).rightOrder) := by
    rw [Prod.snd_neg, neg_inj]
    show ZMod.castHom (oddRight_dvd hw hcc) (ZMod (Rl).rightOrder) (u : ZMod (2 ^ (cc.1 + 1))) = _
    rw [map_natCast, ZMod.natCast_eq_natCast_iff']
    show u % (Rl).rightOrder =
      ((P.frame.replicaBy (P.cyclic.rootDigits oddLam oddLam_ne)).residuePalette.right_grade μ %
        (Rl).rightOrder) % (Rl).rightOrder
    rw [Nat.mod_mod, hμg, localRightOrder_eq, hu, ← hg, Nat.mod_mod]
  refine RowState.of_eq (zsorts_coupon_letters true u p.2).symm rfl
    ⟨_, ∏ i : Fin 4, F.complexEmbedding C ^ sortedLam i,
      Finset.prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ ((map_ne_zero F.complexEmbedding).mpr hC),
      (isPaletteMap_rightLabel (R := Rl) μ hcur).closeOut, fun z => ?_⟩
  obtain ⟨y, ⟨⟩⟩ := z
  obtain ⟨a, rfl⟩ := (oddColour (cc_n_eq hw hcc)).surjective y
  show frameEmb (oddReplicaFrame P)
      ((oddReplicaFrame P).presentation.rightFields.get μ (oddColour (cc_n_eq hw hcc) a)) =
    _ * ogState cc (repDeg cc) (OGen.coupon true u p.2)
      [(oddColour (cc_n_eq hw hcc)).symm (oddColour (cc_n_eq hw hcc) a)]
  rw [Equiv.symm_apply_apply, hvc]
  exact (congrArg (fun t => frameEmb (oddReplicaFrame P) (t (oddColour (cc_n_eq hw hcc) a))) hμv).trans
    (repTable_pattern hw hcc _ hv a)

/-- **Every coupon of the palette of the datum has its palette state** on the local palette of the odd replica, when
the coupons read the replicated values of their patterns (Section 44, the table convention). -/
theorem oddGenState_coupon (hw : CertMatches w P) (hcc : cycOf c w = some cc)
    (hvc : ∀ s u f a, ogState cc (repDeg cc) (OGen.coupon s u f) [a] = repPat cc (repDeg cc) f a) :
    ∀ s u f, OGen.coupon s u f ∈ oddGens cc → OddGenState (frameEmb (oddReplicaFrame P)) cc (oddLeft_dvd hw hcc)
      (oddRight_dvd hw hcc) (oddColour (cc_n_eq hw hcc)) (OGen.coupon s u f) := by
  intro s u f hm
  obtain ⟨p, hp, rfl, hu⟩ := coupon_mem_oddGens hm
  cases s
  · have hp' : p ∈ cc.2.2.2.2.1 := hp
    rw [(cycOf_shores hcc).2.1] at hp'
    exact oddGenState_couponLeft hw hcc hp' hu (hvc false u p.2)
  · have hp' : p ∈ cc.2.2.2.2.2.1 := hp
    rw [(cycOf_shores hcc).2.2] at hp'
    exact oddGenState_couponRight hw hcc hp' hu (hvc true u p.2)

end Coupons

end SymPlGH.Evaluation.Odd.Record
