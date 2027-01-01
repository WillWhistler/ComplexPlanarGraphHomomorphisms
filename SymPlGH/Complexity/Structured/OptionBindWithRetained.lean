module

public import SymPlGH.Complexity.Structured.OptionMapWithRetained
public import SymPlGH.Complexity.Structured.ProductRouting

/-!
# Costed optional bind with a retained input
-/

@[expose] public section

namespace SymPlGH.Complexity.Structured

/-- The polynomial-time program sending `(value,retained)` to `value.bind (fun entry => client.run
    (entry,retained))`. -/
noncomputable def bindOptionWithRetained {A B C : Type}
    {a : BitEncoding A} {b : BitEncoding B} {c : BitEncoding C}
    (client : Program (A × B) (Option C) (prodBitEncoding a b) (optionBitEncoding c)) (fallback : A) :
    Program (Option A × B) (Option C) (prodBitEncoding (optionBitEncoding a) b) (optionBitEncoding c) :=
  let pair := prodBitEncoding a (optionBitEncoding c)
  (projectSecond a (optionBitEncoding c)).comp
    ((optionGetD pair (fallback,none)).comp (mapOptionWithRetained client fallback))

/-- The program binds an optional value through the client, passing the retained input along. -/
@[simp] theorem bindOptionWithRetained_run {A B C : Type}
    {a : BitEncoding A} {b : BitEncoding B} {c : BitEncoding C}
    (client : Program (A × B) (Option C) (prodBitEncoding a b) (optionBitEncoding c))
    (fallback : A) (value : Option A) (retained : B) :
    (bindOptionWithRetained client fallback).run (value,retained) =
      value.bind (fun entry => client.run (entry,retained)) := by
  cases value <;> simp only [bindOptionWithRetained,Program.comp_run,projectSecond_run,mapOptionWithRetained_run,
    optionGetD_run,Option.map_none,Option.map_some,Option.getD_none,Option.getD_some,Option.bind_none,Option.bind_some]

/-- A dependent second write receives the first reply and the original input. -/
noncomputable def followWithOptionalWrite {A B C : Type}
    {a : BitEncoding A} {b : BitEncoding B} {c : BitEncoding C}
    (first : Program A (Option B) a (optionBitEncoding b))
    (last : Program (B × A) (Option C) (prodBitEncoding b a) (optionBitEncoding c))
    (base : B) (fallback : C) : Program A (Option (B × C)) a (optionBitEncoding (prodBitEncoding b c)) :=
  let attach := (optionSome (prodBitEncoding b c)).comp (swapProduct c b)
  let keep := (bindOptionWithRetained attach fallback).comp (last.fanout (projectFirst b a))
  (bindOptionWithRetained keep base).comp (first.fanout (Program.identity a))

/-- The program runs the first optional step and, when it succeeds, pairs its result with the
    output of the second step. -/
@[simp] theorem followWithOptionalWrite_run {A B C : Type}
    {a : BitEncoding A} {b : BitEncoding B} {c : BitEncoding C}
    (first : Program A (Option B) a (optionBitEncoding b))
    (last : Program (B × A) (Option C) (prodBitEncoding b a) (optionBitEncoding c))
    (base : B) (fallback : C) (input : A) :
    (followWithOptionalWrite first last base fallback).run input =
      (first.run input).bind (fun next => (last.run (next,input)).map (fun written => (next,written))) := by
  simp only [followWithOptionalWrite,Program.comp_run,Program.fanout_run,Program.identity_run,
    bindOptionWithRetained_run,projectFirst_run,swapProduct_run,optionSome_run]
  congr 1
  funext next
  cases last.run (next,input) <;> rfl

end SymPlGH.Complexity.Structured
