module

public import SymPlGH.Decision.Compile.Bal.Graded.Checks

/-!
# The test of a grading part is primitive recursive

Lemma 44.1 and Theorem 45.2: the letter table, the required identities and memberships and the test
`gpOK` are primitive recursive functions of the shape and the grading part (`gpOK_primrec`).
-/

@[expose] public section

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Compile.Bal.Graded

open SymPlGH.Decision.Compile.Bal Primrec

section Comp

variable {α : Type} [Primcodable α]

/-! ### The constructors of forms, in composed form -/

section Forms

variable {V : α → LTab} (hV : Primrec V)
include hV

/-- `tid` is primitive recursive in its arguments. -/
theorem c_tid {X : α → List ℕ} (hX : Primrec X) : Primrec fun a => (V a).tid (X a) := pr_tid.comp hV hX
/-- `ttens` is primitive recursive in its arguments. -/
theorem c_ttens {f g : α → TM} (hf : Primrec f) (hg : Primrec g) : Primrec fun a => (V a).ttens (f a) (g a) :=
  pr_ttens.comp (Primrec.pair hV (Primrec.pair hf hg))
/-- `twl` is primitive recursive in its arguments. -/
theorem c_twl {X : α → List ℕ} {g : α → TM} (hX : Primrec X) (hg : Primrec g) :
    Primrec fun a => (V a).twl (X a) (g a) := pr_twl.comp (Primrec.pair hV (Primrec.pair hX hg))
/-- `twr` is primitive recursive in its arguments. -/
theorem c_twr {f : α → TM} {Y : α → List ℕ} (hf : Primrec f) (hY : Primrec Y) :
    Primrec fun a => (V a).twr (f a) (Y a) := pr_twr.comp (Primrec.pair hV (Primrec.pair hf hY))
/-- `tassoc` is primitive recursive in its arguments. -/
theorem c_tassoc {X Y Z : α → List ℕ} (hX : Primrec X) (hY : Primrec Y) (hZ : Primrec Z) :
    Primrec fun a => (V a).tassoc (X a) (Y a) (Z a) :=
  pr_tassoc.comp (Primrec.pair hV (Primrec.pair hX (Primrec.pair hY hZ)))
/-- `tlam` is primitive recursive in its arguments. -/
theorem c_tlam {X : α → List ℕ} (hX : Primrec X) : Primrec fun a => (V a).tlam (X a) := pr_tlam.comp hV hX
/-- `trho` is primitive recursive in its arguments. -/
theorem c_trho {X : α → List ℕ} (hX : Primrec X) : Primrec fun a => (V a).trho (X a) := pr_trho.comp hV hX

end Forms

/-- `tcomp` is primitive recursive in its arguments. -/
theorem c_tcomp {f g : α → TM} (hf : Primrec f) (hg : Primrec g) : Primrec fun a => tcomp (f a) (g a) :=
  pr_tcomp.comp hf hg
/-- `tadj` is primitive recursive in its arguments. -/
theorem c_tadj {f : α → TM} (hf : Primrec f) : Primrec fun a => tadj (f a) := pr_tadj.comp hf
/-- `tsmul` is primitive recursive in its arguments. -/
theorem c_tsmul {k : α → ℕ} {f : α → TM} (hk : Primrec k) (hf : Primrec f) : Primrec fun a => tsmul (k a) (f a) :=
  pr_tsmul.comp hk hf
/-- `teq` is primitive recursive in its arguments. -/
theorem c_teq {f g : α → TM} (hf : Primrec f) (hg : Primrec g) : Primrec fun a => teq (f a) (g a) :=
  pr_teq.comp hf hg
/-- `LTab.tslot` is primitive recursive in its arguments. -/
theorem c_tslot {X Y : α → List ℕ} {k : α → ℕ} (hX : Primrec X) (hY : Primrec Y) (hk : Primrec k) :
    Primrec fun a => LTab.tslot (X a) (Y a) (k a) := pr_tslot.comp (Primrec.pair hX (Primrec.pair hY hk))

/-- Forming the one-element list of a primitive recursive function is primitive recursive. -/
theorem c_single {β : Type} [Primcodable β] {f : α → β} (hf : Primrec f) : Primrec fun a => [f a] :=
  list_cons.comp hf (const [])

/-- `zeroId` is primitive recursive in its arguments. -/
theorem c_zeroId {t : α → TM} (ht : Primrec t) : Primrec fun x => zeroId (t x) :=
  Primrec.pair (list_append.comp (list_append.comp (snd.comp (snd.comp ht)) (snd.comp (snd.comp ht)))
    (const [((5 : ℕ), (0 : ℕ), (0 : ℕ))])) (snd.comp (snd.comp ht))

/-! ### Letter data -/

/-- The function `lS` is primitive recursive. -/
theorem pr_lS : Primrec lS := fst.comp (fst.comp snd)
/-- The function `lSb` is primitive recursive. -/
theorem pr_lSb : Primrec lSb := snd.comp (fst.comp snd)
/-- Taking the component `.2.2.1.1` of a tuple is primitive recursive. -/
theorem pr_lcup : Primrec fun ℓ : GLetC => ℓ.2.2.1.1 := fst.comp (fst.comp (snd.comp snd))
/-- Taking the component `.2.2.1.2.1` of a tuple is primitive recursive. -/
theorem pr_llam : Primrec fun ℓ : GLetC => ℓ.2.2.1.2.1 := fst.comp (snd.comp (fst.comp (snd.comp snd)))
/-- Taking the component `.2.2.1.2.2` of a tuple is primitive recursive. -/
theorem pr_llamI : Primrec fun ℓ : GLetC => ℓ.2.2.1.2.2 := snd.comp (snd.comp (fst.comp (snd.comp snd)))
/-- Taking the component `.2.2.2` of a tuple is primitive recursive. -/
theorem pr_lcupR : Primrec fun ℓ : GLetC => ℓ.2.2.2 := snd.comp (snd.comp snd)

section Letter

variable {V : α → LTab} {ℓ : α → GLetC} (hV : Primrec V) (hℓ : Primrec ℓ)
include hV hℓ

/-- The one-element code list `[lS ℓ]` of the grading letter is primitive recursive in the letter. -/
theorem c_S : Primrec fun a => [lS (ℓ a)] := c_single (pr_lS.comp hℓ)
/-- The one-element code list `[lSb ℓ]` of the conjugate grading letter is primitive recursive in
    the letter. -/
theorem c_Sb : Primrec fun a => [lSb (ℓ a)] := c_single (pr_lSb.comp hℓ)

/-- `cupT` is primitive recursive as a function of the tuple of its arguments. -/
theorem c_cupT : Primrec fun a => cupT (ℓ a) :=
  c_tslot (const [0]) (list_cons.comp (pr_lSb.comp hℓ) (c_single (pr_lS.comp hℓ))) (pr_lcup.comp hℓ)

/-- `cupRT` is primitive recursive as a function of the tuple of its arguments. -/
theorem c_cupRT : Primrec fun a => cupRT (ℓ a) :=
  c_tslot (const [0]) (list_cons.comp (pr_lS.comp hℓ) (c_single (pr_lSb.comp hℓ))) (pr_lcupR.comp hℓ)

/-- `wrapL` is primitive recursive in its arguments. -/
theorem c_wrapL {A : α → List ℕ} (hA : Primrec A) : Primrec fun a => wrapL (ℓ a) (A a) :=
  list_append.comp (list_append.comp (c_S hV hℓ) hA) (c_Sb hV hℓ)

/-- `fmT` is primitive recursive in its arguments. -/
theorem c_fmT {f : α → TM} (hf : Primrec f) : Primrec fun a => fmT (V a) (ℓ a) (f a) :=
  c_twl hV (c_S hV hℓ) (c_twr hV hf (c_Sb hV hℓ))

/-- `kapT` is primitive recursive in its arguments. -/
theorem c_kapT {X Y : α → List ℕ} (hX : Primrec X) (hY : Primrec Y) :
    Primrec fun a => kapT (V a) (ℓ a) (X a) (Y a) :=
  c_tcomp (c_tassoc hV hX (c_Sb hV hℓ) (list_append.comp (c_S hV hℓ) hY))
    (c_twl hV hX (c_tcomp (c_tcomp (c_tassoc hV (c_Sb hV hℓ) (c_S hV hℓ) hY)
      (c_twr hV (c_tadj (c_cupT hV hℓ)) hY)) (c_tlam hV hY)))

/-- `muT` is primitive recursive in its arguments. -/
theorem c_muT {A B : α → List ℕ} (hA : Primrec A) (hB : Primrec B) :
    Primrec fun a => muT (V a) (ℓ a) (A a) (B a) :=
  c_tcomp (c_tassoc hV (c_S hV hℓ) (list_append.comp hA (c_Sb hV hℓ))
      (list_append.comp (list_append.comp (c_S hV hℓ) hB) (c_Sb hV hℓ)))
    (c_twl hV (c_S hV hℓ) (c_tcomp (c_kapT hV hℓ hA (list_append.comp hB (c_Sb hV hℓ)))
      (c_tassoc hV hA hB (c_Sb hV hℓ))))

/-- `rhoT` is primitive recursive in its arguments. -/
theorem c_rhoT {A : α → List ℕ} (hA : Primrec A) : Primrec fun a => rhoT (V a) (ℓ a) (A a) :=
  c_tcomp (c_muT hV hℓ hA (const [0])) (c_fmT hV hℓ (c_trho hV hA))

/-- `ellT` is primitive recursive in its arguments. -/
theorem c_ellT {B : α → List ℕ} (hB : Primrec B) : Primrec fun a => ellT (V a) (ℓ a) (B a) :=
  c_tcomp (c_muT hV hℓ (const [0]) hB) (c_fmT hV hℓ (c_tlam hV hB))

end Letter

/-- `findWrap` is primitive recursive as a function of the tuple of its arguments. -/
theorem pr_findWrap : Primrec fun x : List WrapC × ℕ × ℕ => findWrap x.1 x.2.1 x.2.2 := by
  have hp : Primrec₂ fun (x : List WrapC × ℕ × ℕ) (w : WrapC) => decide (w.1 = x.2.1 ∧ w.2.1 = x.2.2) :=
    (PrimrecPred.and (Primrec.eq.comp (fst.comp snd) (fst.comp (snd.comp fst)))
      (Primrec.eq.comp (fst.comp (snd.comp snd)) (snd.comp (snd.comp fst)))).decide.to₂
  exact (Primrec.list_find? fst hp).of_eq fun _ => rfl

/-! ### Presentations by sums of words -/

/-- The function `sumTerms` is primitive recursive. -/
alias pr_sumTerms := SymPlGH.Decision.Compile.Bal.sumTerms_primrec

/-- `presJs` is primitive recursive in its arguments. -/
theorem c_presJs {X : α → List ℕ} {ss : α → List SumC} (hX : Primrec X) (hs : Primrec ss) :
    Primrec fun a => presJs (X a) (ss a) :=
  (list_map hs (c_tslot (hX.comp fst) (fst.comp snd) (snd.comp snd)).to₂).of_eq fun _ => rfl

/-- `sumId` is primitive recursive in its arguments. -/
theorem c_sumId {V : α → LTab} {X : α → List ℕ} {js : α → List TM} (hV : Primrec V) (hX : Primrec X)
    (hj : Primrec js) : Primrec fun a => sumId (V a) (X a) (js a) :=
  Primrec.pair (pr_sumTerms.comp (list_map hj (snd.comp (snd.comp (c_tcomp snd (c_tadj snd)))).to₂))
    (snd.comp (snd.comp (c_tid hV hX)))

/-- `memOf` is primitive recursive in its arguments. -/
theorem c_memOf {jA jB f : α → TM} (hA : Primrec jA) (hB : Primrec jB) (hf : Primrec f) :
    Primrec fun a => memOf (jA a) (jB a) (f a) :=
  Primrec.pair (fst.comp (snd.comp hA)) (Primrec.pair (fst.comp (snd.comp hB))
    (snd.comp (snd.comp (c_tcomp (c_tcomp (c_tadj hA) hf) hB))))

/-- `blockMems` is primitive recursive in its arguments. -/
theorem c_blockMems {js : α → List TM} (hj : Primrec js) : Primrec fun a => blockMems (js a) := by
  have inner : Primrec₂ fun (a : α) (t : TM) =>
      (js a).map fun k => ((t.2.1, k.2.1, (tcomp (tadj t) k).2.2) : List ℕ × List ℕ × List MTok) :=
    (list_map (hj.comp fst) (Primrec.pair (fst.comp (snd.comp (snd.comp fst)))
      (Primrec.pair (fst.comp (snd.comp snd)) (snd.comp (snd.comp (c_tcomp (c_tadj (snd.comp fst)) snd))))).to₂)
  exact (list_flatMap hj inner).of_eq fun _ => rfl

/-- `memsOf` is primitive recursive in its arguments. -/
theorem c_memsOf {LA LB : α → List TM} {f : α → TM} (hA : Primrec LA) (hB : Primrec LB) (hf : Primrec f) :
    Primrec fun a => memsOf (LA a) (LB a) (f a) := by
  have inner : Primrec₂ fun (a : α) (t : TM) => (LB a).map fun t' => memOf t t' (f a) :=
    (list_map (hB.comp fst) (c_memOf (snd.comp fst) snd (hf.comp (fst.comp fst))).to₂)
  exact (list_flatMap hA inner).of_eq fun _ => rfl

/-- `pairsT` is primitive recursive in its arguments. -/
theorem c_pairsT {V : α → LTab} {LA LB : α → List TM} (hV : Primrec V) (hA : Primrec LA) (hB : Primrec LB) :
    Primrec fun a => pairsT (V a) (LA a) (LB a) := by
  have inner : Primrec₂ fun (a : α) (t : TM) => (LB a).map fun t' => (V a).ttens t t' :=
    (list_map (hB.comp fst) (c_ttens (hV.comp (fst.comp fst)) (snd.comp fst) snd).to₂)
  exact (list_flatMap hA inner).of_eq fun _ => rfl

/-- The products of the summands of two presentations, each followed by the adjoint of one comparison. -/
theorem c_prodMap {V : α → LTab} {LA LB : α → List TM} {M : α → TM} (hV : Primrec V) (hA : Primrec LA)
    (hB : Primrec LB) (hM : Primrec M) :
    Primrec fun a => (LA a).flatMap fun t => (LB a).map fun t' => tcomp (tadj (M a)) ((V a).ttens t t') := by
  have inner : Primrec₂ fun (a : α) (t : TM) => (LB a).map fun t' => tcomp (tadj (M a)) ((V a).ttens t t') :=
    (list_map (hB.comp fst) (c_tcomp (c_tadj (hM.comp (fst.comp fst)))
      (c_ttens (hV.comp (fst.comp fst)) (snd.comp fst) snd)).to₂)
  exact (list_flatMap hA inner).of_eq fun _ => rfl

/-- `jW` is primitive recursive in its arguments. -/
theorem c_jW {ℓ : α → GLetC} {W : α → List WrapC} {li x : α → ℕ} (hℓ : Primrec ℓ) (hW : Primrec W)
    (hli : Primrec li) (hx : Primrec x) : Primrec fun a => jW (ℓ a) (W a) (li a) (x a) := by
  have hf := pr_findWrap.comp (Primrec.pair hW (Primrec.pair hli hx))
  have hL : Primrec fun a => wrapL (ℓ a) [x a] := c_wrapL (V := fun _ => (default : LTab)) (const (default : LTab)) hℓ (c_single hx)
  refine (option_casesOn hf (c_single (Primrec.pair hL (Primrec.pair (c_single hx) (const []))))
    (c_presJs (hL.comp fst) (snd.comp (snd.comp snd))).to₂).of_eq fun a => ?_
  simp only [jW]
  cases findWrap (W a) (li a) (x a) <;> rfl

/-- `wpStep` is primitive recursive as a function of the tuple of its arguments. -/
theorem pr_wpStep : Primrec fun y : (LTab × GLetC × List WrapC × ℕ) × ℕ × Option (List TM × List ℕ) =>
    wpStep y.1.1 y.1.2.1 y.1.2.2.1 y.1.2.2.2 y.2.1 y.2.2 := by
  have V : Primrec fun y : (LTab × GLetC × List WrapC × ℕ) × ℕ × Option (List TM × List ℕ) => y.1.1 := fst.comp fst
  have ℓ : Primrec fun y : (LTab × GLetC × List WrapC × ℕ) × ℕ × Option (List TM × List ℕ) => y.1.2.1 :=
    fst.comp (snd.comp fst)
  have W : Primrec fun y : (LTab × GLetC × List WrapC × ℕ) × ℕ × Option (List TM × List ℕ) => y.1.2.2.1 :=
    fst.comp (snd.comp (snd.comp fst))
  have li : Primrec fun y : (LTab × GLetC × List WrapC × ℕ) × ℕ × Option (List TM × List ℕ) => y.1.2.2.2 :=
    snd.comp (snd.comp (snd.comp fst))
  have x : Primrec fun y : (LTab × GLetC × List WrapC × ℕ) × ℕ × Option (List TM × List ℕ) => y.2.1 :=
    fst.comp snd
  have hj := c_jW ℓ W li x
  have hn := Primrec.pair hj (c_single x)
  have hs : Primrec₂ fun (y : (LTab × GLetC × List WrapC × ℕ) × ℕ × Option (List TM × List ℕ))
      (p : List TM × List ℕ) =>
      ((jW y.1.2.1 y.1.2.2.1 y.1.2.2.2 y.2.1).flatMap fun t => p.1.map fun t' =>
        tcomp (tadj (muT y.1.1 y.1.2.1 [y.2.1] p.2)) (y.1.1.ttens t t'), y.2.1 :: p.2) :=
    (Primrec.pair (c_prodMap (V.comp fst) (hj.comp fst) (fst.comp snd)
      (c_muT (V.comp fst) (ℓ.comp fst) (c_single (x.comp fst)) (snd.comp snd)))
      (list_cons.comp (x.comp fst) (snd.comp snd))).to₂
  refine (option_some.comp (option_casesOn (snd.comp snd) hn hs)).of_eq fun y => ?_
  rcases y with ⟨_, _, _ | _⟩ <;> rfl

/-- `wpj` is primitive recursive in its arguments. -/
theorem c_wpj {V : α → LTab} {ℓ : α → GLetC} {W : α → List WrapC} {li : α → ℕ} {X : α → List ℕ}
    (hV : Primrec V) (hℓ : Primrec ℓ) (hW : Primrec W) (hli : Primrec li) (hX : Primrec X) :
    Primrec fun a => wpj (V a) (ℓ a) (W a) (li a) (X a) := by
  have P : Primrec fun a => (V a, ℓ a, W a, li a) := Primrec.pair hV (Primrec.pair hℓ (Primrec.pair hW hli))
  have hf : Primrec fun a => (X a).foldr (wpStep (V a) (ℓ a) (W a) (li a)) none :=
    list_foldr hX (const none) (pr_wpStep.comp (Primrec.pair (P.comp fst) snd)).to₂
  refine (option_casesOn hf (c_jW hℓ hW hli (const 0)) (fst.comp snd).to₂).of_eq fun a => ?_
  simp only [wpj]
  cases (X a).foldr (wpStep (V a) (ℓ a) (W a) (li a)) none <;> rfl

/-- `invId` is primitive recursive in its arguments. -/
theorem c_invId {a b : α → ℕ} (ha : Primrec a) (hb : Primrec b) : Primrec fun x => invId (a x) (b x) :=
  Primrec.pair (pr_cons (pr_tok (const 0) ha (const 0)) (pr_cons (pr_tok (const 0) hb (const 0))
    (pr_cons (const _) pr_nil))) (const _)

/-- The function `letIds` is primitive recursive. -/
theorem pr_letIds : Primrec₂ letIds := by
  have V : Primrec fun x : LTab × GLetC => x.1 := fst
  have ℓ : Primrec fun x : LTab × GLetC => x.2 := snd
  have S := c_S V ℓ
  have Sb := c_Sb V ℓ
  have cup := c_cupT V ℓ
  refine (pr_cons (c_teq (c_tcomp cup (c_tadj cup)) (c_tsmul (pr_llam.comp ℓ) (c_tid V (const [0]))))
    (pr_cons (c_invId (pr_llam.comp ℓ) (pr_llamI.comp ℓ))
    (pr_cons (c_teq (c_tcomp (c_tcomp (c_tcomp (c_tcomp (c_tadj (c_tlam V S)) (c_twr V (c_cupRT V ℓ) S))
      (c_tassoc V S Sb S)) (c_twl V S (c_tadj cup))) (c_trho V S)) (c_tid V S))
    (pr_cons (c_teq (c_tcomp (c_tcomp (c_tcomp (c_tcomp (c_tadj (c_trho V Sb)) (c_twl V Sb (c_cupRT V ℓ)))
      (c_tassoc V Sb S Sb)) (c_twr V (c_tadj cup) Sb)) (c_tlam V Sb)) (c_tid V Sb)) pr_nil)))).to₂

/-- `wrapIds` is primitive recursive as a function of the tuple of its arguments. -/
theorem pr_wrapIds : Primrec fun x : LTab × GLetC × WrapC => wrapIds x.1 x.2.1 x.2.2 := by
  have V : Primrec fun x : LTab × GLetC × WrapC => x.1 := fst
  have ℓ : Primrec fun x : LTab × GLetC × WrapC => x.2.1 := fst.comp snd
  have w : Primrec fun x : LTab × GLetC × WrapC => x.2.2 := snd.comp snd
  have L := c_wrapL V ℓ (c_single (fst.comp (snd.comp w)))
  exact c_single (c_sumId V L (c_presJs L (snd.comp (snd.comp w))))

/-- The function `wrapMems` is primitive recursive. -/
theorem pr_wrapMems : Primrec₂ wrapMems := by
  have ℓ : Primrec fun x : GLetC × WrapC => x.1 := fst
  have w : Primrec fun x : GLetC × WrapC => x.2 := snd
  have L := c_wrapL (V := fun _ => (default : LTab)) (const (default : LTab)) ℓ (c_single (fst.comp (snd.comp w)))
  exact (c_blockMems (c_presJs L (snd.comp (snd.comp w)))).to₂

/-- `letMems` is primitive recursive as a function of the tuple of its arguments. -/
theorem pr_letMems : Primrec fun x : (LTab × GLetC × List WrapC × ℕ) × List ℕ × List (List ℕ × List ℕ × ℕ) =>
    letMems x.1.1 x.1.2.1 x.1.2.2.1 x.1.2.2.2 x.2.1 x.2.2 := by
  have V : Primrec fun x : (LTab × GLetC × List WrapC × ℕ) × List ℕ × List (List ℕ × List ℕ × ℕ) => x.1.1 :=
    fst.comp fst
  have ℓ : Primrec fun x : (LTab × GLetC × List WrapC × ℕ) × List ℕ × List (List ℕ × List ℕ × ℕ) => x.1.2.1 :=
    fst.comp (snd.comp fst)
  have W : Primrec fun x : (LTab × GLetC × List WrapC × ℕ) × List ℕ × List (List ℕ × List ℕ × ℕ) => x.1.2.2.1 :=
    fst.comp (snd.comp (snd.comp fst))
  have li : Primrec fun x : (LTab × GLetC × List WrapC × ℕ) × List ℕ × List (List ℕ × List ℕ × ℕ) => x.1.2.2.2 :=
    snd.comp (snd.comp (snd.comp fst))
  have objs : Primrec fun x : (LTab × GLetC × List WrapC × ℕ) × List ℕ × List (List ℕ × List ℕ × ℕ) => x.2.1 :=
    fst.comp snd
  have gens : Primrec fun x : (LTab × GLetC × List WrapC × ℕ) × List ℕ × List (List ℕ × List ℕ × ℕ) => x.2.2 :=
    snd.comp snd
  have jU := c_jW ℓ W li (const 0)
  have h1 := list_append.comp (c_memsOf (c_pairsT V jU jU) jU (c_rhoT V ℓ (const [0])))
    (c_memsOf (c_pairsT V jU jU) jU (c_ellT V ℓ (const [0])))
  have hobj : Primrec₂ fun (x : (LTab × GLetC × List WrapC × ℕ) × List ℕ × List (List ℕ × List ℕ × ℕ)) (a : ℕ) =>
      memsOf (pairsT x.1.1 (jW x.1.2.1 x.1.2.2.1 x.1.2.2.2 a) (jW x.1.2.1 x.1.2.2.1 x.1.2.2.2 0))
          (jW x.1.2.1 x.1.2.2.1 x.1.2.2.2 a) (rhoT x.1.1 x.1.2.1 [a]) ++
        memsOf (pairsT x.1.1 (jW x.1.2.1 x.1.2.2.1 x.1.2.2.2 0) (jW x.1.2.1 x.1.2.2.1 x.1.2.2.2 a))
          (jW x.1.2.1 x.1.2.2.1 x.1.2.2.2 a) (ellT x.1.1 x.1.2.1 [a]) := by
    have ja : Primrec fun y : ((LTab × GLetC × List WrapC × ℕ) × List ℕ × List (List ℕ × List ℕ × ℕ)) × ℕ =>
        jW y.1.1.2.1 y.1.1.2.2.1 y.1.1.2.2.2 y.2 := c_jW (ℓ.comp fst) (W.comp fst) (li.comp fst) snd
    have j0 : Primrec fun y : ((LTab × GLetC × List WrapC × ℕ) × List ℕ × List (List ℕ × List ℕ × ℕ)) × ℕ =>
        jW y.1.1.2.1 y.1.1.2.2.1 y.1.1.2.2.2 0 := jU.comp fst
    exact (list_append.comp (c_memsOf (c_pairsT (V.comp fst) ja j0) ja (c_rhoT (V.comp fst) (ℓ.comp fst) (c_single snd)))
      (c_memsOf (c_pairsT (V.comp fst) j0 ja) ja (c_ellT (V.comp fst) (ℓ.comp fst) (c_single snd)))).to₂
  have h2 := list_flatMap (list_tail.comp objs) hobj
  have hgen : Primrec₂ fun (x : (LTab × GLetC × List WrapC × ℕ) × List ℕ × List (List ℕ × List ℕ × ℕ))
      (e : List ℕ × List ℕ × ℕ) => memsOf (wpj x.1.1 x.1.2.1 x.1.2.2.1 x.1.2.2.2 e.1)
        (wpj x.1.1 x.1.2.1 x.1.2.2.1 x.1.2.2.2 e.2.1) (fmT x.1.1 x.1.2.1 (LTab.tslot e.1 e.2.1 e.2.2)) :=
    (c_memsOf (c_wpj (V.comp fst) (ℓ.comp fst) (W.comp fst) (li.comp fst) (fst.comp snd))
      (c_wpj (V.comp fst) (ℓ.comp fst) (W.comp fst) (li.comp fst) (fst.comp (snd.comp snd)))
      (c_fmT (V.comp fst) (ℓ.comp fst) (c_tslot (fst.comp snd) (fst.comp (snd.comp snd))
        (snd.comp (snd.comp snd))))).to₂
  have h3 := list_flatMap gens hgen
  have h4 := c_memsOf (c_single (c_tid V (const [0]))) jU
    (c_tcomp (c_cupRT V ℓ) (c_twl V (c_S V ℓ) (c_tadj (c_tlam V (c_Sb V ℓ)))))
  exact (list_append.comp (list_append.comp (list_append.comp h1 h2) h3) h4).of_eq fun _ => rfl

/-! ### Outer letters -/

/-- The function `traceT` is primitive recursive. -/
theorem pr_traceT : Primrec₂ traceT := by
  have term : Primrec₂ fun (x : LTab × List MTok) (m : ℕ) =>
      [((0 : ℕ), x.1.eCol m, (0 : ℕ)), (4, 0, 0)] ++ x.2 ++ [((2 : ℕ), (0 : ℕ), (0 : ℕ)), (0, x.1.eCol m, 0), (2, 0, 0)] :=
    (list_append.comp (list_append.comp (pr_cons (pr_tok (const 0) (pr_eCol.comp (fst.comp fst) snd) (const 0))
      (pr_cons (const _) pr_nil)) (snd.comp fst))
      (pr_cons (const _) (pr_cons (pr_tok (const 0) (pr_eCol.comp (fst.comp fst) snd) (const 0))
        (pr_cons (const _) pr_nil)))).to₂
  exact (sumTerms_primrec.comp (list_map (list_range.comp (pr_V1.comp fst)) term)).to₂

/-- `aL` is primitive recursive in its arguments. -/
theorem c_aL {V : α → LTab} {c i : α → ℕ} (hV : Primrec V) (hc : Primrec c) (hi : Primrec i) :
    Primrec fun a => (V a).aL (c a) (i a) := pr_aL.comp (Primrec.pair hV (Primrec.pair hc hi))
/-- `aR` is primitive recursive in its arguments. -/
theorem c_aR {V : α → LTab} {c i : α → ℕ} (hV : Primrec V) (hc : Primrec c) (hi : Primrec i) :
    Primrec fun a => (V a).aR (c a) (i a) := pr_aR.comp (Primrec.pair hV (Primrec.pair hc hi))

/-- `cstT` is primitive recursive in its arguments. -/
theorem c_cstT {V : α → LTab} {l i j : α → ℕ} (hV : Primrec V) (hl : Primrec l) (hi : Primrec i)
    (hj : Primrec j) : Primrec fun a => cstT (V a) (l a) (i a) (j a) :=
  pr_traceT.comp hV (pr_cons (pr_tok (const 0) (c_aL hV (const 0) hl) (const 0))
    (pr_cons (pr_tok (const 0) (c_aL hV (const 0) hi) (const 0)) (pr_cons (const _)
      (pr_cons (pr_tok (const 0) (c_aL hV (const 0) hj) (const 0)) (pr_cons (const _) pr_nil)))))

/-- Lists over `range k × range k`. -/
theorem c_pairs {β : Type} [Primcodable β] {k : α → ℕ} {f : α → ℕ → ℕ → β} (hk : Primrec k)
    (hf : Primrec fun x : α × ℕ × ℕ => f x.1 x.2.1 x.2.2) :
    Primrec fun a => (List.range (k a)).flatMap fun i => (List.range (k a)).map fun j => f a i j := by
  have h2 : Primrec₂ fun (x : α × ℕ) (j : ℕ) => f x.1 x.2 j :=
    (hf.comp (Primrec.pair (fst.comp fst) (Primrec.pair (snd.comp fst) snd))).to₂
  exact list_flatMap (list_range.comp hk) (list_map (list_range.comp (hk.comp fst)) h2).to₂

/-- The function `outerIds` is primitive recursive. -/
theorem pr_outerIds : Primrec₂ outerIds := by
  have V : Primrec fun x : LTab × ℕ => x.1 := fst
  have c : Primrec fun x : LTab × ℕ => x.2 := snd
  have k := pr_V1.comp V
  -- the families over (x, i, j) and (x, i)
  have Lt : ∀ {β : Type} [Primcodable β] {y : β → LTab × ℕ} {i : β → ℕ}, Primrec y → Primrec i →
      Primrec fun b => [((0 : ℕ), (y b).1.aL (y b).2 (i b), (0 : ℕ))] :=
    fun hy hi => c_single (pr_tok (const 0) (c_aL (fst.comp hy) (snd.comp hy) hi) (const 0))
  have Rt : ∀ {β : Type} [Primcodable β] {y : β → LTab × ℕ} {i : β → ℕ}, Primrec y → Primrec i →
      Primrec fun b => [((0 : ℕ), (y b).1.aR (y b).2 (i b), (0 : ℕ))] :=
    fun hy hi => c_single (pr_tok (const 0) (c_aR (fst.comp hy) (snd.comp hy) hi) (const 0))
  have xf : Primrec fun z : (LTab × ℕ) × ℕ × ℕ => z.1 := fst
  have zi : Primrec fun z : (LTab × ℕ) × ℕ × ℕ => z.2.1 := fst.comp snd
  have zj : Primrec fun z : (LTab × ℕ) × ℕ × ℕ => z.2.2 := snd.comp snd
  have sumL : ∀ (rev : Bool), Primrec fun z : (LTab × ℕ) × ℕ × ℕ =>
      sumTerms ((List.range z.1.1.kd).map fun l =>
        cstT z.1.1 l (if rev then z.2.2 else z.2.1) (if rev then z.2.1 else z.2.2) ++
          (if rev then [((0 : ℕ), z.1.1.aR z.1.2 l, (0 : ℕ))] else [((0 : ℕ), z.1.1.aL z.1.2 l, (0 : ℕ))]) ++
          [((3 : ℕ), (0 : ℕ), (0 : ℕ))]) := by
    intro rev
    have term : Primrec₂ fun (z : (LTab × ℕ) × ℕ × ℕ) (l : ℕ) =>
        cstT z.1.1 l (if rev then z.2.2 else z.2.1) (if rev then z.2.1 else z.2.2) ++
          (if rev then [((0 : ℕ), z.1.1.aR z.1.2 l, (0 : ℕ))] else [((0 : ℕ), z.1.1.aL z.1.2 l, (0 : ℕ))]) ++
          [((3 : ℕ), (0 : ℕ), (0 : ℕ))] := by
      cases rev
      · exact (list_append.comp (list_append.comp (c_cstT (fst.comp (fst.comp fst)) snd (zi.comp fst) (zj.comp fst))
          (Lt (xf.comp fst) snd)) (const _)).to₂
      · exact (list_append.comp (list_append.comp (c_cstT (fst.comp (fst.comp fst)) snd (zj.comp fst) (zi.comp fst))
          (Rt (xf.comp fst) snd)) (const _)).to₂
    exact sumTerms_primrec.comp (list_map (list_range.comp (pr_V1.comp (fst.comp xf))) term)
  have mulLf := c_pairs k (f := fun (x : LTab × ℕ) i j =>
      ([((0 : ℕ), x.1.aL x.2 i, (0 : ℕ))] ++ [((0 : ℕ), x.1.aL x.2 j, (0 : ℕ))] ++ [((2 : ℕ), (0 : ℕ), (0 : ℕ))],
        sumTerms ((List.range x.1.kd).map fun l => cstT x.1 l i j ++ [((0 : ℕ), x.1.aL x.2 l, (0 : ℕ))] ++
          [((3 : ℕ), (0 : ℕ), (0 : ℕ))])))
    (Primrec.pair (list_append.comp (list_append.comp (Lt xf zi) (Lt xf zj)) (const _)) (sumL false))
  have mulRf := c_pairs k (f := fun (x : LTab × ℕ) i j =>
      ([((0 : ℕ), x.1.aR x.2 i, (0 : ℕ))] ++ [((0 : ℕ), x.1.aR x.2 j, (0 : ℕ))] ++ [((2 : ℕ), (0 : ℕ), (0 : ℕ))],
        sumTerms ((List.range x.1.kd).map fun l => cstT x.1 l j i ++ [((0 : ℕ), x.1.aR x.2 l, (0 : ℕ))] ++
          [((3 : ℕ), (0 : ℕ), (0 : ℕ))])))
    (Primrec.pair (list_append.comp (list_append.comp (Rt xf zi) (Rt xf zj)) (const _)) (sumL true))
  have commf := c_pairs k (f := fun (x : LTab × ℕ) i j =>
      ([((0 : ℕ), x.1.aL x.2 i, (0 : ℕ))] ++ [((0 : ℕ), x.1.aR x.2 j, (0 : ℕ))] ++ [((2 : ℕ), (0 : ℕ), (0 : ℕ))],
        [((0 : ℕ), x.1.aR x.2 j, (0 : ℕ))] ++ [((0 : ℕ), x.1.aL x.2 i, (0 : ℕ))] ++ [((2 : ℕ), (0 : ℕ), (0 : ℕ))]))
    (Primrec.pair (list_append.comp (list_append.comp (Lt xf zi) (Rt xf zj)) (const _))
      (list_append.comp (list_append.comp (Rt xf zj) (Lt xf zi)) (const _)))
  have unitf : ∀ (right : Bool), Primrec fun x : LTab × ℕ =>
      (sumTerms ((List.range x.1.kd).map fun i => traceT x.1 [((0 : ℕ), x.1.aL 0 i, (0 : ℕ))] ++
        (if right then [((0 : ℕ), x.1.aR x.2 i, (0 : ℕ))] else [((0 : ℕ), x.1.aL x.2 i, (0 : ℕ))]) ++
        [((3 : ℕ), (0 : ℕ), (0 : ℕ))]), [((1 : ℕ), x.1.dimC x.2, (0 : ℕ))]) := by
    intro right
    have term : Primrec₂ fun (x : LTab × ℕ) (i : ℕ) => traceT x.1 [((0 : ℕ), x.1.aL 0 i, (0 : ℕ))] ++
        (if right then [((0 : ℕ), x.1.aR x.2 i, (0 : ℕ))] else [((0 : ℕ), x.1.aL x.2 i, (0 : ℕ))]) ++
        [((3 : ℕ), (0 : ℕ), (0 : ℕ))] := by
      have tr : Primrec fun y : (LTab × ℕ) × ℕ => traceT y.1.1 [((0 : ℕ), y.1.1.aL 0 y.2, (0 : ℕ))] :=
        pr_traceT.comp (fst.comp fst) (c_single (pr_tok (const 0) (c_aL (fst.comp fst) (const 0) snd)
          (const 0)))
      cases right
      · exact (list_append.comp (list_append.comp tr (Lt fst snd)) (const _)).to₂
      · exact (list_append.comp (list_append.comp tr (Rt fst snd)) (const _)).to₂
    exact Primrec.pair (sumTerms_primrec.comp (list_map (list_range.comp k) term))
      (c_single (pr_tok (const 1) (pr_dimC.comp V c) (const 0)))
  have saf : ∀ (right : Bool), Primrec fun x : LTab × ℕ => (List.range x.1.kd).map fun i =>
      ((if right then [((0 : ℕ), x.1.aR x.2 i, (0 : ℕ))] else [((0 : ℕ), x.1.aL x.2 i, (0 : ℕ))]) ++
        [((4 : ℕ), (0 : ℕ), (0 : ℕ))],
        (if right then [((0 : ℕ), x.1.aR x.2 i, (0 : ℕ))] else [((0 : ℕ), x.1.aL x.2 i, (0 : ℕ))])) := by
    intro right
    cases right
    · exact list_map (list_range.comp k) (Primrec.pair (list_append.comp (Lt fst snd) (const _)) (Lt fst snd)).to₂
    · exact list_map (list_range.comp k) (Primrec.pair (list_append.comp (Rt fst snd) (const _)) (Rt fst snd)).to₂
  refine (list_append.comp (list_append.comp (list_append.comp (list_append.comp (list_append.comp
    (list_append.comp mulLf (c_single (unitf false))) (saf false)) mulRf) (c_single (unitf true))) (saf true))
    commf).to₂.of_eq fun V c => rfl

end Comp

end SymPlGH.Decision.Compile.Bal.Graded
