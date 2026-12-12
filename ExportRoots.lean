import Lean
import StarHeight

open Lean

/-- Export all safe project declarations, including private helpers.
    The exporter follows their transitive dependencies. -/
def isProject (name : Name) : Bool := (`StarHeight).isPrefixOf name || (`OAI.Computability.StarHeight).isPrefixOf name

run_cmd do
  let env ← getEnv
  for mod in env.header.modules, data in env.header.moduleData do
    if isProject mod.module then
      for info in data.constants do
        unless info.isUnsafe || info.isPartial do
          IO.println info.name.toString
