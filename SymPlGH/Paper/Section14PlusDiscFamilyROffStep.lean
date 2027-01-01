module

public import SymPlGH.Paper.Section14PlusDiscFamilyROff

/-! The right-offset stack transition on a single token (Lemma 14.36). -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured
  SymPlGH.Paper.Decorations SymPlGH.Evaluation.Odd.Record
open SymPlGH.Record.Direct (finTypeBits)
open SymPlGH.Record.Direct.CompileProg (NB BB ifProgram ifProgram_run)
open SymPlGH.Record.Direct.CoreProg (dropP dropP_run natProgram natProgram_run mapWithProgram mapWithProgram_run
  entProgram entProgram_run inProgram inProgram_run)
open SymPlGH.Evaluation.Odd.Record.EvenProg (getDP getDP_run consP consP_run appP appP_run
  isNatProgram isNatProgram_run orBP orBP_run)

section Translate

variable {H : Type} [Group H] [Fintype H] {I : Type} {eI : BitEncoding I}
  (xs : Program I (List H) eI (listBitEncoding (finTypeBits H))) (h : Program I H eI (finTypeBits H))

def rOffTranslateP : Program I (List H) eI (listBitEncoding (finTypeBits H)) :=
  mapWithProgram xs
    ((ofFiniteDomain (prodBitEncoding (finTypeBits H) (finTypeBits H)) (finTypeBits H) fun z => z.1 * z.2⁻¹).comp
      ((entProgram (finTypeBits H)).fanout (inProgram h)))

private theorem rOffTranslateP_run (x : I) :
    (rOffTranslateP xs h).run x = (xs.run x).map (· * (h.run x)⁻¹) := by
  simp only [rOffTranslateP, mapWithProgram_run, Program.comp_run, ofFiniteDomain_run, Program.fanout_run,
    entProgram_run, inProgram_run]

end Translate

variable (H : Type) [Group H] [Fintype H]

/-- Each branch reads at most two frames. Empty frames have identity permutation and no offsets. -/
def rOffStepP : Program (ROffState H × ROffTok H) (ROffState H)
    (prodBitEncoding (rOffStateBits H) (rOffTokBits H)) (rOffStateBits H) :=
  let st := projectFirst (rOffStateBits H) (rOffTokBits H)
  let tok := projectSecond (rOffStateBits H) (rOffTokBits H)
  let tag := (projectFirst NB _).comp tok
  let fields := (projectSecond NB _).comp tok
  let marked := (projectFirst BB _).comp fields
  let pair := (projectSecond BB _).comp fields
  let a := (projectFirst (finTypeBits H) (finTypeBits H)).comp pair
  let b := (projectSecond (finTypeBits H) (finTypeBits H)).comp pair
  let rest := dropP (natProgram 1) st
  let f := getDP (natProgram 0) st (1, [])
  let g := getDP (natProgram 0) rest (1, [])
  let fx := (projectFirst (finTypeBits H) _).comp f
  let gx := (projectFirst (finTypeBits H) _).comp g
  let fs := (projectSecond (finTypeBits H) _).comp f
  let gs := (projectSecond (finTypeBits H) _).comp g
  let mul := ofFiniteDomain (prodBitEncoding (finTypeBits H) (finTypeBits H)) (finTypeBits H) fun z => z.1 * z.2
  let fa := mul.comp (fx.fanout a)
  let ba := mul.comp (b.fanout a)
  let one := constant (prodBitEncoding (rOffStateBits H) (rOffTokBits H)) (finTypeBits H) 1
  let shifted := consP one (rOffTranslateP fs b)
  ifProgram (orBP (isNatProgram tag 0) (isNatProgram tag 1))
    (consP (fx.fanout (consP one fs)) rest) <|
  ifProgram (isNatProgram tag 2) (consP ((mul.comp (b.fanout fa)).fanout shifted) rest) <|
  ifProgram (isNatProgram tag 3) (consP (ba.fanout (constant _ _ [1])) st) <|
  ifProgram (isNatProgram tag 4)
    (consP (ba.fanout (consP one (ifProgram marked (dropP (natProgram 1) fs) fs))) rest) <|
  ifProgram (isNatProgram tag 5) (consP ((mul.comp (b.fanout fx)).fanout shifted) rest) <|
  ifProgram (isNatProgram tag 6) (consP (constant _ (rOffFrameBits H) (1, [])) st) <|
  ifProgram (isNatProgram tag 7)
    (consP ((mul.comp (gx.fanout fx)).fanout (appP (rOffTranslateP fs gx) gs)) (dropP (natProgram 1) rest)) <|
  ifProgram (isNatProgram tag 8) (consP (fa.fanout fs) rest) st

private theorem rOffTag_true {I : Type} {eI : BitEncoding I} (k : Program I ℕ eI NB) (n : ℕ) (x : I) :
    (isNatProgram k n).run x = true ↔ k.run x = n := by
  rw [isNatProgram_run, decide_eq_true_iff]

theorem rOffStepP_run (s : ROffState H) (t : ROffTok H) :
    (rOffStepP H).run (s, t) = rOffStep s t := by
  have hhead (l : ROffState H) : l.getD 0 (1, []) = l.headD (1, []) := by cases l <;> rfl
  simp only [rOffStepP, rOffStep, ifProgram_run, orBP_run, rOffTag_true, Bool.or_eq_true,
    consP_run, appP_run, rOffTranslateP_run, Program.comp_run, Program.fanout_run,
    ofFiniteDomain_run, projectFirst_run, projectSecond_run, getDP_run, dropP_run, natProgram_run,
    constant_run, hhead, List.drop_one]


end SymPlGH.Paper.Section14Record
