import TextLogic.Read

/-!
# JSON output

Readings written as JSON, one object per sentence, so that tools in any
language can use them. The shape is documented in `spec/OUTPUT.md`.
-/

namespace TextLogic.Json

def escape (s : String) : String :=
  s.foldl (fun acc c =>
    if c == '"' then acc ++ "\\\""
    else if c == '\\' then acc ++ "\\\\"
    else if c == '\n' then acc ++ "\\n"
    else if c == '\t' then acc ++ "\\t"
    else if c == '\r' then acc ++ "\\r"
    else if c.toNat < 32 then acc
    else acc.push c) ""

def str (s : String) : String := "\"" ++ escape s ++ "\""

def arr (xs : List String) : String := "[" ++ ",".intercalate xs ++ "]"

def obj (kvs : List (String × String)) : String :=
  "{" ++ ",".intercalate (kvs.map fun kv => str kv.1 ++ ":" ++ kv.2) ++ "}"

def strs (xs : List String) : String := arr (xs.map str)

def term : Term → String
  | .ent k => obj [("ent", strs k)]
  | .var x => obj [("var", str x)]

def atom (a : Atom) : String :=
  obj [("pred", str a.pred), ("time", str a.time.render),
       ("args", arr (a.args.map fun g => obj [("role", str g.role), ("term", term g.term)]))]

def form : Form → String
  | .atom a => obj [("op", str "atom"), ("atom", atom a)]
  | .tt => obj [("op", str "true")]
  | .ff => obj [("op", str "false")]
  | .neg φ => obj [("op", str "not"), ("arg", form φ)]
  | .and φ ψ => obj [("op", str "and"), ("left", form φ), ("right", form ψ)]
  | .or φ ψ => obj [("op", str "or"), ("left", form φ), ("right", form ψ)]
  | .cond k φ ψ =>
    obj [("op", str "if"), ("kind", str k.render), ("antecedent", form φ), ("consequent", form ψ)]
  | .link k d m =>
    obj [("op", str "link"), ("kind", str k.render), ("dep", form d), ("main", form m),
         ("dep_asserted", if k.assertsDep then "true" else "false")]
  | .all x r b => obj [("op", str "all"), ("var", str x), ("restr", form r), ("body", form b)]
  | .ex x r b => obj [("op", str "some"), ("var", str x), ("restr", form r), ("body", form b)]
  | .gen x r b => obj [("op", str "generic"), ("var", str x), ("restr", form r), ("body", form b)]
  | .eq s t => obj [("op", str "eq"), ("left", term s), ("right", term t)]
  | .modal m φ => obj [("op", str "modal"), ("kind", str m.render), ("arg", form φ)]
  | .att c e h φ =>
    obj [("op", str "attitude"), ("class", str c.render), ("event", atom e), ("holder", term h),
         ("content", form φ)]
  | .ask x φ => obj [("op", str "ask"), ("var", str x), ("arg", form φ)]
  | .unread note ws => obj [("op", str "unread"), ("note", str note), ("words", strs ws)]

def choice (c : Choice) : String :=
  obj [("kind", str c.kind), ("anchor", str c.anchor), ("taken", str c.taken),
       ("options", arr (c.options.map fun o => obj [("label", str o.1), ("rule", str o.2)])),
       ("evidence", strs c.evidence)]

def reading (r : Reading) : String :=
  obj [("refs", strs r.refs), ("words", toString r.words), ("conn", strs r.conn),
       ("text", str r.form.render), ("form", form r.form),
       ("background", arr (r.background.map form)),
       ("background_text", strs (r.background.map fun φ => φ.render)),
       ("rules", strs r.rules), ("choices", arr (r.choices.map choice)),
       ("skipped", strs r.skipped),
       ("drops", arr (r.drops.map fun d => arr [str d.1, toString d.2])),
       ("setting", str r.frame.why),
       ("oracle", if r.frame.oracle then "true" else "false"),
       ("speaker", match r.speaker with
         | some (a, h) => obj [("event", atom a), ("holder", term h)]
         | none => "null"),
       ("speech_path", strs r.speechPath),
       ("quote_level", toString r.qdepth),
       ("quote_speaker", str r.qspeaker),
       ("named", arr (r.named.map fun p => obj [("label", str p.1), ("holder", term p.2)])),
       ("figures", arr (r.figures.map fun f =>
         obj [("kind", str f.1), ("lemma", str f.2.1), ("found", str f.2.2)])),
       -- Local dictionary annotations never travel with a corpus projection.
       ("senses", arr []),
       ("free_vars", strs r.freeVars),
       ("figure_words", arr (r.figureWords.map fun f => obj [("kind", str f.1), ("id", str f.2)])),
       ("unread", toString (r.form.unreadWords + (r.background.map fun φ => φ.unreadWords).sum))]

end TextLogic.Json
